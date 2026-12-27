import Enforcer.Strategy

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V} {z : V}

/-- Count live incidences by vertices and by original edge labels. -/
lemma incidence (S : Finset V) (E : Edges V) :
    ∑ x ∈ S, degree E x = ∑ e ∈ E, (e ∩ S).card := by
  calc
    _ = ∑ x ∈ S, ∑ e ∈ E, if x ∈ e then 1 else 0 := by
      simp [← sum_filter, degree, star]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter, show S.filter (· ∈ e) = e ∩ S by ext; simp [and_comm]]
      simp

lemma fan_bound (hl : Linear E) (hz : z ∈ S) :
    2 * degree E z ≤ (S.card - 1) + deficit S E z := by
  have hb : ∑ e ∈ star E z, (e ∩ S.erase z).card ≤ S.card - 1 := by
    rw [← incidence, ← card_erase_of_mem hz]
    calc
      _ ≤ ∑ _ ∈ S.erase z, 1 := sum_le_sum fun v hv =>
        hl.shared (mem_erase.mp hv).1.symm
      _ = _ := by simp
  have h : 2 * degree E z ≤
      ∑ e ∈ star E z, ((e ∩ S.erase z).card + (3 - (e ∩ S).card)) := by
    calc
      _ = ∑ _ ∈ star E z, 2 := by simp [degree, Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun e he => by
        have := shrink hz (mem_star.mp he).2
        omega
  rw [sum_add_distrib] at h
  unfold deficit
  omega

lemma cost_bound (hu : UniqueSingles S E) (hr : RankThree S E) (hz : z ∈ S) :
    cost S E z ≤ degree E z + deficit S E z + 1 := by
  let A := star E z
  have h : (A.filter (fun e => e ∩ S = {z})).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨he, heq⟩ := mem_filter.mp he
    obtain ⟨hf, hfq⟩ := mem_filter.mp hf
    exact hu z e (mem_star.mp he).1 heq f (mem_star.mp hf).1 hfq
  calc
    _ ≤ ∑ e ∈ A, (1 + (3 - (e ∩ S).card) + if e ∩ S = {z} then 1 else 0) := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨hem, hze⟩ := mem_star.mp he
      have hm := mem_inter.mpr ⟨hze, hz⟩
      have hp := card_pos.mpr (show (e ∩ S).Nonempty from ⟨z, hm⟩)
      have h3 := hr e hem
      unfold value
      rcases (show (e ∩ S).card = 1 ∨ (e ∩ S).card = 2 ∨ (e ∩ S).card = 3 by omega)
        with a | a | a
      · obtain ⟨v, hv⟩ := card_eq_one.mp a
        rw [hv] at hm
        have eq := mem_singleton.mp hm
        subst v
        simp [hv]
      · rw [a]; omega
      · rw [a]; omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter]
      simpa [degree, deficit, A] using Nat.add_le_add_left h (degree E z + deficit S E z)

lemma Single.deficit_le (hs : Single S E z) (hu : UniqueSingles S E) :
    deficit S E z ≤ degree E z + 1 := by
  have hz := hs.mem
  obtain ⟨e, he, eq⟩ := hs
  have hem : e ∈ star E z := mem_star.mpr ⟨he, (mem_inter.mp
    (show z ∈ e ∩ S by simp [eq])).1⟩
  have hb : ∑ f ∈ (star E z).erase e, (3 - (f ∩ S).card) ≤ ((star E z).erase e).card := by
    calc
      _ ≤ ∑ _ ∈ (star E z).erase e, 1 := by
        refine sum_le_sum fun f hf => ?_
        obtain ⟨hne, hf⟩ := mem_erase.mp hf
        obtain ⟨hm, hzf⟩ := mem_star.mp hf
        have hz' := mem_inter.mpr ⟨hzf, hz⟩
        have hp := card_pos.mpr (show (f ∩ S).Nonempty from ⟨z, hz'⟩)
        by_contra! h
        obtain ⟨v, hv⟩ := card_eq_one.mp (show (f ∩ S).card = 1 by omega)
        rw [hv] at hz'
        have := mem_singleton.mp hz'
        subst v
        exact hne (hu z f hm hv e he eq)
      _ = _ := by simp
  unfold deficit degree
  rw [← add_sum_erase _ _ hem, eq, card_singleton]
  have := card_erase_add_one hem
  omega

/-- Either comparison suffices, and the choice may depend on z. -/
def Enough (S : Finset V) (E : Edges V) :=
  S.Nonempty ∧ ∀ z ∈ S,
    S.card + 2 * degree E z + 1 < weight S E ∨
    5 * S.card + 4 * deficit S E z ≤ 3 * weight S E

lemma Enough.live (h : Enough S E) : E.Nonempty := by
  have hp := card_pos.mpr h.1
  obtain ⟨z, hz⟩ := h.1
  have := h.2 z hz
  exact weight_pos (S := S) (E := E) (n := 0) (by omega)

lemma Enough.step {T : Finset V} {F : Edges V} (h : Enough S E)
    (r : Round S E T F) (ht : T.card % 2 = 1) : Enough T F := by
  refine ⟨card_pos.mp (by omega), fun z hz => ?_⟩
  have hd := r.deg z
  have hl := r.localBound z hz
  have hi := h.2 z (r.sub hz)
  rcases r.count with h' | h' <;> omega

/-- Paying for the first singleton leaves strictly more than one
unit of weight per vertex on the board without its endpoint. -/
lemma Enough.remainder (h : Enough S E) (hr : RankThree S E) (hl : Linear E)
    (hu : UniqueSingles S E) (hs : Single S E z) :
    (S.erase z).card < weight (S.erase z) (delete E z) := by
  have hz := hs.mem
  have hcost := cost_bound hu hr hz
  have hdeg := hs.deficit_le hu
  have hfan := fan_bound hl hz
  have hdel := weight_delete S E z
  have hcard := card_erase_add_one hz
  have := h.2 z hz
  omega

theorem Enough.wins (h : Enough S E) (hr : RankThree S E) (hl : Linear E)
    (hu : UniqueSingles S E) : WinsLast S E := by
  refine greedy 1 (by decide) Enough Enough.live Enough.step ?_ hr hl hu h
  intro T F z hr' hl' h' hu' hz
  exact hz.reserveLast (againstLast (hr'.mono (erase_subset ..) (filter_subset ..))
    (hl'.subset (filter_subset ..)) (h'.remainder hr' hl' hu' hz))

theorem density {D : ℕ} (hr : RankThree S E) (hl : Linear E) (hg : Large S E)
    (hd : ∀ x ∈ S, degree E x ≤ D) (hw : S.card + 2 * D + 1 < weight S E) :
    WinsLast S E := by
  obtain ⟨e, he⟩ := weight_pos hw
  have h2 := (hg e he).trans (card_le_card inter_subset_right)
  refine Enough.wins ⟨card_pos.mp (by omega), fun z hz => .inl ?_⟩ hr hl hg.unique
  have := hd z hz
  omega
