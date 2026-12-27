import Enforcer.Turns

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}
  {x y z u v : V} {q : ℕ}

/-- At equality even one vertex of degree at least two suffices. -/
theorem againstEq (hr : RankThree S E) (hl : Linear E)
    (hw : S.card ≤ weight S E) (hz : z ∈ S) (hd : 2 ≤ degree E z) :
    WinsAgainstLast S E := by
  rcases large_or_small S E with hg | he | ⟨v,hv⟩
  · have b : Board S E := ⟨hl,hr,hg⟩
    by_cases hs : S.card < weight S E
    · exact againstLast hr hl hs
    have hm : (S.filter fun v => deficit S E v = 0).Nonempty := by
      by_contra hn
      have ha (v) (hv : v ∈ S) : 1 ≤ deficit S E v := by
        by_contra! h
        exact hn ⟨v,mem_filter.mpr ⟨hv,by omega⟩⟩
      have hsum : 3 * (S.erase z).card ≤ ∑ v ∈ S.erase z, (cost S E v + deficit S E v) := by
        calc
          _ = ∑ _ ∈ S.erase z, 3 := by simp [Nat.mul_comm]
          _ ≤ _ := sum_le_sum fun v hv => by
            have := ha v (mem_erase.mp hv).2
            have := b.price v
            have := b.def_le v
            omega
      have := ha z hz
      have := b.price z
      have := card_erase_add_one hz
      have ht := b.budget
      rw [← add_sum_erase _ _ hz] at ht
      omega
    unfold WinsAgainstLast
    by_cases he : S.card % 2 = 0
    · simp only [he,decide_true]
      obtain ⟨y,hy,mi⟩ := exists_min_image _ (cost S E) hm
      obtain ⟨hy,h0⟩ := mem_filter.mp hy
      have := card_erase_add_one hy
      refine .play hy (.reply (card_pos.mp (by omega)) fun x hx => ?_)
      have r : Turn S E y x := ⟨b,hy,hx⟩
      have ho : (rest S y x).card % 2 = 0 := by have := r.card; omega
      suffices WinsAgainstLast (rest S y x) (delete E y) by
        simpa only [WinsAgainstLast,ho,decide_true] using this
      by_cases hx0 : deficit S E x = 0
      · have := mi x (mem_filter.mpr ⟨r.mem,hx0⟩)
        have := r.edge r.ne
        have := r.gain
        have := r.card
        exact againstLast r.rank' (r.del y).lin (by omega)
      · obtain ⟨v,hv,hn,hp⟩ := b.hasPair r.mem (Nat.pos_of_ne_zero hx0)
        have hvy : v ≠ y := by
          rintro rfl
          rw [link_comm] at hp
          have := b.edge hn.symm
          omega
        exact (r.threat hv hvy hn hp).againstLast
    · simp only [he,decide_false]
      refine .reply ⟨z,hz⟩ fun x hx => ?_
      have := card_erase_add_one hx
      have ho : (S.erase x).card % 2 = 0 := by omega
      have h := againstLast (hr.mono (erase_subset x S) (Subset.refl E)) hl
        (by rw [weight_avoid hr hx]; omega)
      simpa only [WinsAgainstLast,ho,decide_true] using h
  · exact .complete he
  · exact hv.againstLast

lemma degree_loss (hl : Linear E) (h : v ≠ y) :
    degree E v ≤ degree (delete E y) v + 1 := by
  have a : meet E v y ≤ 1 := hl.shared h
  have := degree_split E v y
  omega

lemma Single.sufficient (hs : Single S E z) (hr : RankThree S E) (hl : Linear E)
    (hw : S.card + cost S E z ≤ weight S E) : WinsLast S E := by
  have := weight_delete S E z
  have := card_erase_add_one hs.mem
  exact hs.reserveLast (Enforcer.againstLast (hr.mono (erase_subset ..) (filter_subset ..))
    (hl.subset (filter_subset ..)) (by omega))

lemma Bad.shortfall (r : Bad S E y x) (hs : Single (rest S y x) (delete E y) z) :
    weight (rest S y x) (delete E y) <
      (rest S y x).card + cost (rest S y x) (delete E y) z :=
  Nat.lt_of_not_ge fun hw => r.loss (hs.sufficient r.rank' (r.del y).lin hw)

/-- If a new singleton misses the strict test by at most one, all vertices
outside the three named ones had degree at most three before the round. -/
lemma Bad.tight (r : Bad S E y x) (hs : Single (rest S y x) (delete E y) z)
    (hw : (rest S y x).card + cost (rest S y x) (delete E y) z ≤
      weight (rest S y x) (delete E y) + 1)
    (hv : v ∈ S) (hvy : v ≠ y) (hvx : v ≠ x) (hvz : v ≠ z) :
    degree E v ≤ 3 := by
  have hm : v ∈ (rest S y x).erase z :=
    mem_erase.mpr ⟨hvz, mem_erase.mpr ⟨hvx,mem_erase.mpr ⟨hvy,hv⟩⟩⟩
  have := degree_loss r.lin hvy
  have := degree_loss (r.del y).lin hvz
  have := card_erase_add_one hs.mem
  have := weight_delete (rest S y x) (delete E y) z
  by_contra! hh
  exact r.loss (hs.reserveLast (againstEq (r.rank'.mono (erase_subset ..) (filter_subset ..))
    ((r.del y).lin.subset (filter_subset ..)) (by omega) hm (by omega)))

end Enforcer
