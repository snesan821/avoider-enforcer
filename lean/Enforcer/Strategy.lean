import Enforcer.Weights

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S T : Finset V} {E F : Edges V}

/-- Different surviving edge labels cannot both represent the same
singleton at the first move where one occurs. -/
def UniqueSingles (S : Finset V) (E : Edges V) :=
  ∀ z : V, ∀ e ∈ E, e ∩ S = {z} → ∀ f ∈ E, f ∩ S = {z} → e = f

lemma Large.unique (hg : Large S E) : UniqueSingles S E := by
  intro z e he eq
  have h := hg e he
  simp [eq] at h

lemma Large.after (hg : Large S E) (hl : Linear E) (x : V) :
    UniqueSingles (S.erase x) E := by
  intro z e he eq f hf eq'
  have aux : ∀ a ∈ E, a ∩ S.erase x = {z} → x ∈ a ∧ z ∈ a ∧ z ≠ x := by
    intro a ha ea
    have hm : z ∈ a ∩ S.erase x := by simp [ea]
    obtain ⟨hz, hzs⟩ := mem_inter.mp hm
    refine ⟨?_, hz, (mem_erase.mp hzs).1⟩
    by_contra hn
    rw [stay hn] at ea
    have := hg a ha
    simp [ea] at this
  obtain ⟨hxe, hze, hn⟩ := aux e he eq
  obtain ⟨hxf, hzf, _⟩ := aux f hf eq'
  exact hl he hf hn hze hxe hzf hxf

lemma large_or_small (S : Finset V) (E : Edges V) :
    Large S E ∨ (∃ e ∈ E, Disjoint e S) ∨ ∃ z, Single S E z := by
  by_cases hg : Large S E
  · exact .inl hg
  unfold Large at hg
  push Not at hg
  obtain ⟨e, he, h⟩ := hg
  right
  by_cases he0 : (e ∩ S).card = 0
  · exact .inl ⟨e, he, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp he0)⟩
  obtain ⟨z, hz⟩ := card_eq_one.mp (show (e ∩ S).card = 1 by omega)
  exact .inr ⟨z, e, he, hz⟩

/-- The first Avoider move or a whole round starting with Enforcer.
These inequalities are established for actual legal moves below. -/
structure Round (S : Finset V) (E : Edges V) (T : Finset V) (F : Edges V) : Prop where
  sub : T ⊆ S
  deg : ∀ z, degree F z ≤ degree E z
  localBound : ∀ z ∈ T, deficit T F z ≤ deficit S E z + 1
  count : (T.card + 1 = S.card ∧ weight S E ≤ weight T F) ∨
          (T.card + 2 = S.card ∧ weight S E ≤ weight T F + 2)

lemma opening (hr : RankThree S E) (hl : Linear E) {x : V} (hx : x ∈ S) :
    Round S E (S.erase x) E :=
  ⟨erase_subset .., fun _ => le_rfl, fun _ hz => deficit_avoid hl hx (mem_erase.mp hz).1,
    .inl ⟨card_erase_add_one hx, by rw [weight_avoid hr hx]; omega⟩⟩

lemma response (hr : RankThree S E) (hl : Linear E) (hg : Large S E)
    {x y : V} (hy : y ∈ S) (hmin : ∀ v ∈ S, cost S E y ≤ cost S E v) (hx : x ∈ S.erase y) :
    Round S E ((S.erase y).erase x) (delete E y) := by
  have hl' := hl.subset (show delete E y ⊆ E from filter_subset ..)
  have hr' := hr.mono (erase_subset y S) (show delete E y ⊆ E from filter_subset ..)
  refine ⟨(erase_subset ..).trans (erase_subset ..), fun z => degree_delete E z y, ?_, .inr ⟨?_, ?_⟩⟩
  · intro z hz
    exact (deficit_avoid hl' hx (mem_erase.mp hz).1).trans
      (Nat.add_le_add_right (deficit_delete S E z y) 1)
  · have := card_erase_add_one hy
    have := card_erase_add_one hx
    omega
  · obtain ⟨hne, hxS⟩ := mem_erase.mp hx
    have hm := (hmin x hxS).trans (cost_drop hl hg hne)
    have hd := weight_delete S E y
    have ha := weight_avoid hr' hx
    omega

/-- Play at minimum cost and continue to the first small target. The
parameter b is the parity on which it is Enforcer's turn. -/
theorem greedy (b : ℕ) (hb : b ≤ 1) (P : Finset V → Edges V → Prop)
    (live : ∀ {S E}, P S E → E.Nonempty)
    (step : ∀ {S E T F}, P S E → Round S E T F → T.card % 2 = b → P T F)
    (finish : ∀ {S E z}, RankThree S E → Linear E → P S E → UniqueSingles S E →
      Single S E z → Wins S E (decide (S.card % 2 = b)))
    {S : Finset V} {E : Edges V} (hr : RankThree S E) (hl : Linear E)
    (hu : UniqueSingles S E) (hp : P S E) : Wins S E (decide (S.card % 2 = b)) := by
  rcases large_or_small S E with hg | he | ⟨z, hz⟩
  · obtain ⟨e, he⟩ := live hp
    have h2 := (hg e he).trans (card_le_card inter_subset_right)
    have hs : S.Nonempty := card_pos.mp (by omega)
    by_cases ht : S.card % 2 = b
    · simp only [ht, decide_true]
      obtain ⟨y, hy, hm⟩ := exists_min_image S (cost S E) hs
      have hh := card_erase_add_one hy
      refine .play hy (.reply (card_pos.mp (by omega)) fun x hx => ?_)
      have h := response hr hl hg hy hm hx
      have heq := card_erase_add_one hx
      have ht' : ((S.erase y).erase x).card % 2 = b := by omega
      have hf : delete E y ⊆ E := filter_subset ..
      have ih := greedy b hb P live step finish (hr.mono h.sub hf) (hl.subset hf)
        ((hg.delete y).after (hl.subset hf) x) (step hp h ht')
      simpa only [ht', decide_true] using ih
    · simp only [ht, decide_false]
      refine .reply hs fun x hx => ?_
      have h := opening hr hl hx
      have heq := card_erase_add_one hx
      have ht' : (S.erase x).card % 2 = b := by omega
      have ih := greedy b hb P live step finish (hr.mono h.sub (Subset.refl E)) hl
        (hg.after hl x) (step hp h ht')
      simpa only [ht', decide_true] using ih
  · exact .complete he
  · exact finish hr hl hp hu hz
termination_by S.card
decreasing_by all_goals omega

/-- The density lemma for Avoider moving last needs no classification
of connected components. -/
theorem againstLast (hr : RankThree S E) (hl : Linear E)
    (hw : S.card < weight S E) : WinsAgainstLast S E := by
  rcases large_or_small S E with hg | he | ⟨z, hz⟩
  · refine greedy 0 (by decide) (fun S E => S.card < weight S E)
      (fun h => weight_pos h) ?_ (fun _ _ _ _ h => h.againstLast) hr hl hg.unique hw
    intro S E T F h r _
    rcases r.count with h' | h' <;> omega
  · exact .complete he
  · exact hz.againstLast
