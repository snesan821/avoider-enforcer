import Enforcer.Parity

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}
  {x y z u v : V} {q : ℕ}

@[simp] lemma mem_crit : y ∈ crit S E q ↔ y ∈ S ∧ cost S E y + 1 = q := mem_filter

lemma Failure.cheaper (f : Failure S E q) (r : Bad S E y x)
    (h : cost S E x < cost S E y) :
    cost S E y + 1 = q ∧ link S E x y = 2 ∧
    ∃ z ∈ S, z ≠ y ∧ z ≠ x ∧ cost S E z = cost S E x ∧ link S E x z = 2 ∧
      link S E z y = 0 ∧ ∀ v ∈ S, v ≠ y → v ≠ x → v ≠ z → degree E v ≤ 3 := by
  have a := f.strict r.hy
  obtain ⟨z,hz,hn,he,hp,_⟩ := f.matched r.mem ⟨by omega,by intro; omega⟩
  rw [link_comm] at hp
  have hzy : z ≠ y := by rintro rfl; omega
  obtain ⟨hc,hl,hm,hd⟩ := f.other r a hz hzy hn.symm hp he
  exact ⟨hc,hl,z,hz,hzy,hn,he,hp,hm,hd⟩

lemma Failure.base (f : Failure S E q) (hy : y ∈ S) :
    3 ≤ cost S E y ∧ 1 ≤ deficit S E y := by
  obtain ⟨x,r⟩ := f.reply y hy
  have a := f.edge r.ne.symm
  rw [link_comm] at a
  rcases lt_or_ge (cost S E x) (cost S E y) with h|h
  · obtain ⟨hc,hp,_⟩ := f.cheaper r h
    have := f.six
    omega
  · obtain ⟨_,hp,h3,_⟩ := f.equal r h
    omega

lemma Failure.witness (f : Failure S E q) (r : Bad S E y x)
    (h : cost S E y ≤ cost S E x) :
    cost S E x = cost S E y ∧ link S E x y = 2 ∧
    ∃ z ∈ crit S E q, z ≠ x ∧ z ≠ y ∧ link S E z y = 0 := by
  obtain ⟨he,hp,_,z,hz,hw⟩ := f.equal r h
  obtain ⟨hzx,hzy'⟩ := mem_erase.mp hz
  obtain ⟨hzy,hzs⟩ := mem_erase.mp hzy'
  have := f.strict hzs
  exact ⟨he,hp,z,mem_crit.mpr ⟨hzs,by omega⟩,hzx,hzy,by omega⟩

lemma Failure.two (f : Failure S E q) (hy : y ∈ crit S E q) :
    ∃ u ∈ crit S E q, u ≠ y := by
  obtain ⟨hy,hc⟩ := mem_crit.mp hy
  obtain ⟨x,r⟩ := f.reply y hy
  rcases lt_or_ge (cost S E x) (cost S E y) with h|h
  · have hp := (f.cheaper r h).2.1
    obtain ⟨z,r'⟩ := f.reply x r.mem
    have he := (f.forced r' ⟨by omega,by intro; omega⟩).1
    obtain ⟨_,_,u,hu,_,_,hm⟩ := f.witness r' he.ge
    rw [link_comm] at hm
    exact ⟨u,hu,by rintro rfl; omega⟩
  · have he := (f.equal r h).1
    exact ⟨x,mem_crit.mpr ⟨r.mem,by omega⟩,r.ne⟩

def extra (S : Finset V) (E : Edges V) (y : V) := cost S E y + deficit S E y - 4

lemma Failure.sum (f : Failure S E q) :
    (∑ v ∈ S, extra S E v) + S.card = 3*q := by
  have hh : ∑ v ∈ S, (extra S E v + 4) = 3 * weight S E := by
    refine Eq.trans (sum_congr rfl fun v hv => ?_) f.budget
    have := f.base hv
    unfold extra
    omega
  simp [sum_add_distrib] at hh
  have := f.eq
  omega

lemma Failure.three (f : Failure S E q) : (crit S E q).card = 3 := by
  have ho := f.critOdd
  have hs := f.sum
  have hq := f.six
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (crit S E q).card by omega)
  obtain ⟨u,hu,hn⟩ := f.two hy
  have h2 := card_erase_add_one hy
  have h3 := card_pos.mpr (show ((crit S E q).erase y).Nonempty from
    ⟨u,mem_erase.mpr ⟨hn,hu⟩⟩)
  by_contra hh
  have hc : 5 ≤ (crit S E q).card := by omega
  have sub : crit S E q ⊆ S := filter_subset ..
  have := card_le_card sub
  let k := if S.card ≤ 7 then q-3 else q-4
  have a : 5*k ≤ ∑ v ∈ S, extra S E v := by
    calc
      _ ≤ (crit S E q).card * k := Nat.mul_le_mul_right _ hc
      _ = ∑ _ ∈ crit S E q, k := by simp
      _ ≤ ∑ v ∈ crit S E q, extra S E v := sum_le_sum fun v hv => by
        obtain ⟨hv,he⟩ := mem_crit.mp hv
        have := f.base hv
        have := fan_bound f.lin hv
        have := f.price v
        unfold k extra
        split <;> omega
      _ ≤ _ := sum_le_sum_of_subset sub
  have := f.odd
  unfold k at a
  split at a <;> omega

lemma Failure.triple (f : Failure S E q) (hy : y ∈ crit S E q) :
    ∃ u v, u ≠ v ∧ u ≠ y ∧ v ≠ y ∧ u ∈ crit S E q ∧ v ∈ crit S E q ∧
      ∀ t ∈ crit S E q, t ≠ y → t = u ∨ t = v := by
  obtain ⟨u,v,hn,he⟩ := card_eq_two.mp (show ((crit S E q).erase y).card = 2 by
    rw [card_erase_of_mem hy,f.three])
  have hm (t) : t ≠ y ∧ t ∈ crit S E q ↔ t = u ∨ t = v := by
    rw [← mem_erase,he,mem_insert,mem_singleton]
  have hu := (hm u).mpr (.inl rfl)
  have hv := (hm v).mpr (.inr rfl)
  exact ⟨u,v,hn,hu.1,hv.1,hu.2,hv.2,fun t ht h => (hm t).mp ⟨h,ht⟩⟩

end Enforcer
