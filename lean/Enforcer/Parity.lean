import Enforcer.Replies

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}
  {x y z u v : V} {q : ℕ}

private lemma matched_even (A : Finset V) (w : V → ℕ) (P : V → V → Prop)
    (symm : ∀ x y, P x y → P y x) (ir : ∀ x, ¬P x x)
    (eq : ∀ x y, P x y → w x = w y)
    (mate : ∀ y ∈ A, ∃ x ∈ A, P x y ∧ ∀ z ∈ A, P z y → z = x) :
    A.card % 2 = 0 ∧ (∑ x ∈ A, w x) % 2 = 0 := by
  by_cases ha : A.Nonempty
  · obtain ⟨y,hy⟩ := ha
    obtain ⟨x,hx,hp,hu'⟩ := mate y hy
    have hn : x ≠ y := by rintro rfl; exact ir x hp
    have hx' := mem_erase.mpr ⟨hn,hx⟩
    have inv (u v : V) (hv : v ∈ A) (hu : u ∈ rest A y x) (h : P v u) : v ∈ rest A y x := by
      obtain ⟨hux,huy⟩ := mem_erase.mp hu
      obtain ⟨huy,hum⟩ := mem_erase.mp huy
      obtain ⟨t,_,_,ht⟩ := mate x hx
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hv⟩⟩
      · intro he
        subst v
        exact huy ((ht _ hum (symm _ _ h)).trans (ht _ hy (symm _ _ hp)).symm)
      · intro he
        subst v
        exact hux (hu' _ hum (symm _ _ h))
    have c := card_erase_add_one hy
    have d := card_erase_add_one hx'
    have ih := matched_even (rest A y x) w P symm ir eq (by
      intro u hu
      obtain ⟨v,hv,hp,hh⟩ := mate u (mem_erase.mp (mem_erase.mp hu).2).2
      exact ⟨v,inv _ _ hv hu hp,hp,fun z hz => hh z (mem_erase.mp (mem_erase.mp hz).2).2⟩)
    rw [← add_sum_erase _ _ hy,← add_sum_erase _ _ hx']
    have := eq x y hp
    unfold rest at ih
    omega
  · simp [not_nonempty_iff_eq_empty.mp ha]
termination_by A.card
decreasing_by unfold rest; omega

lemma Failure.parity (f : Failure S E q) (L : Finset V)
    (defL : ∀ y, y ∈ L ↔ y ∈ S ∧ Low S E q y) :
    L.card % 2 = 0 ∧ (∑ x ∈ L, cost S E x) % 2 = 0 := by
  refine matched_even L (cost S E)
    (fun x y => x ≠ y ∧ cost S E x = cost S E y ∧ link S E x y = 2)
    (fun x y h => ⟨h.1.symm,h.2.1.symm,(link_comm ..).trans h.2.2⟩)
    (fun _ h => h.1 rfl) (fun _ _ h => h.2.1) ?_
  intro y hy
  obtain ⟨hy,h⟩ := (defL y).mp hy
  obtain ⟨x,hx,hn,he,hp,hu⟩ := f.matched hy h
  exact ⟨x,(defL x).mpr ⟨hx,by unfold Low; rw [he]; exact h⟩,⟨hn,he,hp⟩,
    fun z hz hz' => hu z ((defL z).mp hz).1 hz'.1 hz'.2.1 hz'.2.2⟩

lemma Failure.strict (f : Failure S E q) (hz : z ∈ S) : cost S E z < q := by
  by_contra! hh
  have hq := f.cap z hz
  let L := S.filter (fun v => cost S E v < q)
  have hd : ∀ y, y ∈ L ↔ y ∈ S ∧ Low S E q y := by
    intro y
    simp only [L,mem_filter,Low]
    exact ⟨fun h => ⟨h.1,h.2,fun _ => ⟨z,hz,by omega⟩⟩,fun h => ⟨h.1,h.2.1⟩⟩
  obtain ⟨ha,hb⟩ := f.parity L hd
  let H := S.filter (fun v => ¬cost S E v < q)
  have hc : L.card + H.card = S.card := card_filter_add_card_filter_not ..
  have hs : (∑ x ∈ L, cost S E x) + H.card * q = 3 * weight S E - 2 * pairs S E := by
    have e : ∑ x ∈ H, cost S E x = H.card * q := by
      calc
        _ = ∑ _ ∈ H, q := sum_congr rfl fun x hx => by
          obtain ⟨h1,h2⟩ := mem_filter.mp hx
          exact le_antisymm (f.cap _ h1) (le_of_not_gt h2)
        _ = _ := by simp
    rw [← e]
    have a : (∑ x ∈ L, cost S E x) + (∑ x ∈ H, cost S E x) = ∑ x ∈ S, cost S E x :=
      sum_filter_add_sum_filter_not ..
    rw [a]
    have := f.costs
    omega
  have ho := f.odd
  have hw := f.eq
  have ht := f.costs
  have hm : (H.card * q) % 2 = q % 2 := by
    rw [Nat.mul_mod,show H.card % 2 = 1 by omega,one_mul,Nat.mod_mod]
  omega

def crit (S : Finset V) (E : Edges V) (q : ℕ) := S.filter (fun v => cost S E v + 1 = q)

lemma Failure.critOdd (f : Failure S E q) : (crit S E q).card % 2 = 1 := by
  let L := S.filter (fun v => ¬cost S E v + 1 = q)
  have a := (f.parity L (by
    intro y
    simp only [L,mem_filter,Low]
    constructor
    · rintro ⟨hy,hn⟩
      exact ⟨hy,f.strict hy,fun h => (hn h).elim⟩
    · rintro ⟨hy,_,h⟩
      refine ⟨hy,fun he => ?_⟩
      obtain ⟨v,hv,eq⟩ := h he
      have := f.strict hv
      omega)).1
  have : (crit S E q).card + L.card = S.card := card_filter_add_card_filter_not ..
  have := f.odd
  omega

end Enforcer
