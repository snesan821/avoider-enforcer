import Enforcer.Entry

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}
  {x y z u v : V} {q : ℕ}

/-- Incidence counts with one or two named vertices set aside. -/
lemma Start.bound (b : Start S E q) (hz : z ∈ S) :
    S.card + deficit S E z + 3 * cost S E z + 4 * (pairs S E - deficit S E z)
      ≤ 2 * degree E z + 4 + 3 * q := by
  have h := b.total
  rw [← add_sum_erase _ _ hz] at h
  have := b.price z
  have := b.eq
  have := pair_split S E z
  have := card_erase_add_one hz
  have := sum_lower (A := S.erase z) (k := 4) (f := degree E)
    (fun v hv => b.deg v (mem_erase.mp hv).2)
  omega

lemma Start.high (b : Start S E q) (hz : z ∈ S) (he : q ≤ cost S E z) :
    pairs S E = deficit S E z ∧ cost S E z ≤ q+1 ∧
    ∀ v ∈ S, v ≠ z → deficit S E v ≤ 1 ∧
      degree E v + S.card + deficit S E z + 3 * cost S E z ≤ 2 * degree E z + 8 + 3*q := by
  have := b.bound hz
  have := fan_bound b.lin hz
  have := card_erase_add_one hz
  have := pair_split S E z
  refine ⟨by omega,by omega,?_⟩
  intro v hv hn
  have hv' := mem_erase.mpr ⟨hn,hv⟩
  have h := b.total
  rw [← add_sum_erase _ _ hz, ← add_sum_erase _ _ hv'] at h
  have := sum_lower (A := (S.erase z).erase v) (k := 4) (f := degree E)
    (fun u hu => b.deg u (mem_erase.mp (mem_erase.mp hu).2).2)
  have := card_erase_add_one hv'
  have := b.price z
  have := b.eq
  have := pair_split (S.erase z) (delete E z) v
  have := (b.del z).price v
  have := b.price v
  have := degree_split E v z
  have := cost_split S E v z
  have := b.edge hn
  omega

lemma Start.gap (b : Start S E q) (hz : z ∈ S) (hy : y ∈ S) (hn : z ≠ y) :
    cost S E z ≤ q + link S E z y := by
  by_cases hh : link S E z y = 0
  · have := b.miss hz hy hn hh
    have := b.bound hz
    omega
  · have := b.bound hz
    have := fan_bound b.lin hz
    have := b.many
    omega

/-- A cost-four move only needs to meet equality vertices that miss
three neighbours. -/
def Far (S : Finset V) (E : Edges V) (q : ℕ) (z : V) :=
  cost S E z = q ∧ S.card + deficit S E z = 2 * degree E z + 4

lemma Start.plain (b : Start S E q) (hy : y ∈ S) (hc : cost S E y = 4)
    (h : ∀ z ∈ S, Far S E q z → 0 < link S E z y) : WinsLast S E := by
  apply b.play (y := y) (i := 0)
  refine ⟨hy,hc,.inl rfl,fun z hz hn => b.gap hz hy hn,?_⟩
  intro z hz hn he
  have := b.edge hn
  have := b.bound hz
  have := fan_bound b.lin hz
  have := b.many
  by_cases hf : Far S E q z
  · have := h z hz hf
    omega
  · unfold Far at hf
    omega

lemma Start.heavy (b : Start S E q) (hz : z ∈ S) (hc : q ≤ cost S E z)
    (hl : S.card ≤ deficit S E z + 4) : WinsLast S E := by
  obtain ⟨he,hu,hv⟩ := b.high hz hc
  have hn := b.many
  have hw := b.price z
  have hf := fan_bound b.lin hz
  have hd := b.def_le z
  have hq : 9 ≤ q := by omega
  have ex : ∃ y ∈ S.erase z, degree E y = 4 ∧ deficit S E y = 1 := by
    by_contra! h
    have hs := b.costs
    rw [← add_sum_erase _ _ hz] at hs
    have ht := b.total
    rw [← add_sum_erase _ _ hz] at ht
    have hb : ∑ v ∈ S.erase z, (4 + deficit S E v) ≤ ∑ v ∈ S.erase z, degree E v :=
      sum_le_sum fun v hm => by
        obtain ⟨hn,hs⟩ := mem_erase.mp hm
        have := (hv v hs hn).1
        have := h v hm
        have := b.deg v hs
        by_cases a : degree E v = 4
        · have := h v hm a
          omega
        · omega
    have ha := b.twice
    rw [← add_sum_erase _ _ hz] at ha
    simp [sum_add_distrib] at hb
    have := card_erase_add_one hz
    have := b.eq
    omega
  obtain ⟨y,hy,hy4,hy1⟩ := ex
  obtain ⟨hyz,hy⟩ := mem_erase.mp hy
  have hp : link S E z y = 2 := by
    have := pair_split S E z
    have := pair_split (S.erase z) (delete E z) y
    have := (b.del z).price y
    have := b.price y
    have := degree_split E y z
    have := cost_split S E y z
    have := b.edge hyz
    rw [link_comm]
    omega
  have ha (v) (hm : v ∈ S) (hne : v ≠ z) : cost S E v + 2 ≤ q := by
    have := hv v hm hne
    have := b.price v
    omega
  apply b.play (y := y) (i := 1)
  have := b.price y
  refine ⟨hy,by omega,.inr (by omega),?_,?_⟩
  · intro v hm _
    by_cases hne : v = z
    · subst v; omega
    · have := ha v hm hne
      omega
  · intro v hm _ h
    by_cases hne : v = z
    · subst v
      have := b.bound hz
      have := b.edge hyz.symm
      omega
    · have := ha v hm hne
      omega

lemma Start.noFour (b : Start S E q) (hc : ∀ y ∈ S, cost S E y ≠ 4) : WinsLast S E := by
  have hm (v) (hv : v ∈ S) : 5 ≤ cost S E v := by
    have := b.price v
    have := b.deg v hv
    have := hc v hv
    omega
  by_cases hh : ∃ z ∈ S, q ≤ cost S E z
  · obtain ⟨z,hz,he⟩ := hh
    apply b.heavy hz he
    have hs := b.costs
    rw [← add_sum_erase _ _ hz] at hs
    have := sum_lower (A := S.erase z) (k := 5) (f := cost S E)
      (fun v hv => hm v (mem_erase.mp hv).2)
    have := fan_bound b.lin hz
    have := b.price z
    have := b.eq
    have := pair_split S E z
    have := card_erase_add_one hz
    omega
  push Not at hh
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by have := b.many; omega)
  have := hm v hv
  have := hh v hv
  exact middle b.toBoard b.odd (by omega) b.eq (fun z hz => .inl (hh z hz))

end Enforcer
