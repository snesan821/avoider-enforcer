import Enforcer.Odd
import Enforcer.Lower

/-! The claims of `Statement` and their proofs. -/

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}
  {x y z u v : V} {q : ℕ}

lemma atLeastTwo (hs : S.Nonempty) (board : ∀ e ∈ E, e ⊆ S)
    (hd : ∀ v ∈ S, 4 ≤ degree E v) : 2 ≤ S.card := by
  obtain ⟨z,hz⟩ := hs
  have := hd z hz
  by_contra! hh
  have sub : S ⊆ {z} := fun v hv => mem_singleton.mpr
    (card_le_one.mp (by omega) v hv z hz)
  have h : (star E z).card ≤ 1 := by
    apply card_le_one.mpr
    have a (e) (he : e ∈ star E z) : e = {z} :=
      Subset.antisymm ((board e (mem_star.mp he).1).trans sub)
        (singleton_subset_iff.mpr (mem_star.mp he).2)
    exact fun e he f hf => (a e he).trans (a f hf).symm
  unfold degree at this
  omega

lemma initialSingle (hr : RankThree S E) (hl : Linear E) (hn : 2 ≤ S.card)
    (hd : ∀ v ∈ S, 4 ≤ degree E v) (hs : Single S E z) : WinsLast S E := by
  have hd' (v) (hv : v ∈ S.erase z) : 3 ≤ degree (delete E z) v := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hv
    have := degree_loss hl hne
    have := hd v hm
    omega
  have hr' := hr.mono (erase_subset z S) (show delete E z ⊆ E from filter_subset ..)
  have := card_erase_add_one hs.mem
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (S.erase z).card by omega)
  have := incidence_bound hr' z
  have := sum_lower hd'
  have := hd' v hv
  exact hs.reserveLast (againstEq hr' (hl.subset (filter_subset ..)) (by omega) hv (by omega))

lemma smallStart (b : Board S E) (hn : 2 ≤ S.card) (hs : S.card ≤ 7)
    (hd : ∀ v ∈ S, 4 ≤ degree E v) : WinsLast S E := by
  refine Enough.wins ⟨card_pos.mp (by omega),fun z hz => .inr ?_⟩ b.rank b.lin b.big.unique
  have ha (v) (hv : v ∈ S.erase z) : 1 ≤ deficit (S.erase z) (delete E z) v := by
    have := fan_bound (b.del z).lin hv
    have := card_erase_add_one hz
    have := hd v (mem_erase.mp hv).2
    have := degree_loss b.lin (mem_erase.mp hv).1
    omega
  have := sum_lower ha
  have := (b.del z).twice
  have := pair_split S E z
  have := card_erase_add_one hz
  have := b.total
  have := sum_lower hd
  omega

lemma evenStart (b : Board S E) (hn : 8 ≤ S.card) (ho : S.card % 2 ≠ 1)
    (hd : ∀ v ∈ S, 4 ≤ degree E v) : WinsLast S E := by
  simp only [WinsLast,ho,decide_false]
  refine .reply (card_pos.mp (by omega)) fun x hx => ?_
  have he := card_erase_add_one hx
  have ho' : (S.erase x).card % 2 = 1 := by omega
  have hr := b.rank.mono (erase_subset x S) (Subset.refl E)
  have ht := b.total
  have hl := sum_lower hd
  have hw := weight_avoid b.rank hx
  have hx4 := hd x hx
  have hxw := b.price x
  have bound (z) (hz : z ∈ S.erase x) :
      (S.erase x).card + cost (S.erase x) E z < weight (S.erase x) E := by
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    have h := ht
    rw [← add_sum_erase _ _ hz] at h
    have := sum_lower (A := S.erase z) (k := 4) (f := degree E)
      (fun v hv => hd v (mem_erase.mp hv).2)
    have := fan_bound b.lin hz
    have := card_erase_add_one hz
    have := pair_split S E z
    have := b.price z
    have := b.edge hne
    have hh : cost (S.erase x) E z = cost S E z + link S E z x :=
      weight_avoid (b.sub (show star E z ⊆ E from filter_subset ..)).rank hx
    omega
  suffices WinsLast (S.erase x) E by simpa only [WinsLast,ho',decide_true] using this
  rcases large_or_small (S.erase x) E with hg|he|⟨z,hz⟩
  · exact middle ⟨b.lin,hr,hg⟩ ho' (q := weight (S.erase x) E - (S.erase x).card)
      (by omega) (by omega) (fun z hz => .inl (by have := bound z hz; omega))
  · exact .complete he
  · exact hz.sufficient hr b.lin (bound z hz.mem).le

theorem fourSuffices (hs : S.Nonempty) (board : ∀ e ∈ E, e ⊆ S)
    (hl : Linear E) (rank : ∀ e ∈ E, e.card ≤ 3) (hd : ∀ x ∈ S, 4 ≤ degree E x) :
    WinsLast S E := by
  have hn := atLeastTwo hs board hd
  have hr : RankThree S E := fun e he => (card_le_card inter_subset_left).trans (rank e he)
  rcases large_or_small S E with hg|he|⟨z,hz⟩
  · have b : Board S E := ⟨hl,hr,hg⟩
    by_cases h : S.card ≤ 7
    · exact smallStart b hn h hd
    by_cases ho : S.card % 2 = 1
    · have := sum_lower hd
      have := b.total
      exact Start.wins (q := weight S E - S.card) ⟨b,ho,by omega,by omega,hd⟩
    · exact evenStart b (by omega) ho hd
  · exact .complete he
  · exact initialSingle hr hl hn hd hz

/-- The first claim of `Statement`. -/
theorem minimumFour : MinimumFour := fun _ _ _ _ hs board hl rank hd =>
  fourSuffices hs board hl rank hd

/-- The second claim of `Statement`. `FigureNine` has the edge list. -/
theorem minimumThreeFails : MinimumThreeFails := by
  obtain ⟨a,b,c,d,e,f,g⟩ := FigureNine.minimumThreeFails
  exact ⟨FigureNine.vertices,FigureNine.edges,a,b,c,d,e,⟨0,by decide,f⟩,g⟩

end Enforcer

#print axioms Enforcer.minimumFour
#print axioms Enforcer.minimumThreeFails
