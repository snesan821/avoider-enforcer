import Enforcer.Bridge

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}
  {x y z u v : V} {q : ℕ}

omit [DecidableEq V] in
lemma sum_upper {A : Finset V} {f : V → ℕ} {k : ℕ} (h : ∀ v ∈ A, f v ≤ k) :
    (∑ v ∈ A, f v) ≤ k * A.card :=
  calc
    _ ≤ ∑ _ ∈ A, k := sum_le_sum h
    _ = _ := by simp [Nat.mul_comm]

/-- The smallest excess after the opening. Three disjoint pairs
leave a unique unpaired vertex. -/
lemma seven (b : Board S E) (hn : S.card = 7) (hw : weight S E = 11)
    (hd : ∀ v ∈ S, 3 ≤ degree E v) (hp : 3 ≤ pairs S E)
    (hb : ∀ v ∈ S, deficit S E v ≤ 1) : WinsLast S E := by
  have ht := b.twice
  have := sum_upper hb
  have hcost (v) (hv : v ∈ S) : cost S E v = 3 + deficit S E v := by
    have := b.price v
    have := fan_bound b.lin hv
    have := hd v hv
    have := hb v hv
    omega
  have ex : ∃ y ∈ S, deficit S E y = 0 := by
    by_contra! hh
    have := sum_lower (f := deficit S E) (k := 1) (A := S)
      (fun v hv => by have := hh v hv; omega)
    omega
  obtain ⟨y,hy,h0⟩ := ex
  by_contra hl
  obtain ⟨x,r⟩ := b.bad (by omega) (by omega) hl hy
  have hx : deficit S E x = 1 := by
    rw [← add_sum_erase _ _ hy,← add_sum_erase _ _ r.hx] at ht
    have := sum_upper (A := (S.erase y).erase x) (f := deficit S E) (k := 1)
      (fun v hv => hb v (mem_erase.mp (mem_erase.mp hv).2).2)
    have := hb x r.mem
    have := r.card
    unfold rest at this
    omega
  have hp' := b.hasPair r.mem (by omega)
  obtain ⟨z,hz,hnz,hxz⟩ := hp'
  have hzy : z ≠ y := by
    rintro rfl
    rw [link_comm] at hxz
    have := b.edge r.ne.symm
    omega
  have hs := r.threat hz hzy hnz hxz
  have := r.shortfall hs
  have := (r.rise hs.mem).1
  have := r.gain
  have := r.card
  have := b.edge r.ne.symm
  rw [link_comm S E y x] at this
  have := hcost x r.mem
  have := hcost y hy
  have := hcost z hz
  have := hb z hz
  omega

structure Start (S : Finset V) (E : Edges V) (q : ℕ) : Prop extends Board S E where
  odd : S.card % 2 = 1
  many : 9 ≤ S.card
  eq : weight S E = S.card + q
  deg : ∀ v ∈ S, 4 ≤ degree E v

lemma Start.count (b : Start S E q) : S.card + 4 * pairs S E ≤ 3 * q := by
  have := b.total
  have := b.eq
  have := sum_lower b.deg
  omega

/-- Play a vertex costing 4+i. At equality, require enough neighbours
and enough of the deleted weight to control both local counts. -/
structure First (S : Finset V) (E : Edges V) (q : ℕ) (y : V) (i : ℕ) : Prop where
  mem : y ∈ S
  price : cost S E y = 4+i
  size : i = 0 ∨ i+5 ≤ q
  safe : ∀ z ∈ S, z ≠ y → cost S E z + i ≤ q + link S E z y
  tie : ∀ z ∈ S, z ≠ y → cost S E z + i = q + link S E z y →
    S.card + deficit S E z + 3 * meet E z y ≤ 2 * degree E z + 3 + link S E z y ∧
    i + meet E z y ≤ link S E z y

variable {i k : ℕ}

lemma Start.after (b : Start S E q) (_r : Turn S E y x) :
    ∀ z ∈ rest S y x, 3 ≤ degree (delete E y) z := by
  intro z hz
  obtain ⟨hn,hz⟩ := mem_erase.mp (mem_erase.mp hz).2
  have := degree_loss b.lin hn
  have := b.deg z hz
  omega

lemma Start.next (b : Start S E q) (p : First S E q y i) (r : Bad S E y x) :
    Board (rest S y x) (delete E y) ∧
    (rest S y x).card + q + 1 ≤ weight (rest S y x) (delete E y) + i := by
  have := degree_loss b.lin r.ne
  have := b.deg x r.mem
  have := (b.del y).price x
  have := cost_split S E x y
  have := p.price
  have := r.gain
  have := r.card
  have := b.eq
  refine ⟨?_,by omega⟩
  rcases r.live with a|⟨z,hs⟩
  · exact a
  obtain ⟨hn,hz⟩ := mem_erase.mp (mem_erase.mp hs.mem).2
  have := p.safe z hz hn
  have := r.shortfall hs
  have := r.singleton hs
  have := (r.rise hs.mem).1
  omega

lemma Start.enter (b : Start S E q) (p : First S E q y i) (r : Bad S E y x)
    (b' : Board (rest S y x) (delete E y)) (he : weight (rest S y x) (delete E y) =
      (rest S y x).card + k) (hk : q + 1 ≤ k+i) : WinsLast (rest S y x) (delete E y) := by
  have hn := b.many
  have hc := b.count
  have hi := p.size
  have hr := r.card
  have hp : pairs S E + 3 ≤ pairs (rest S y x) (delete E y) + i := by
    have := r.newPairs
    have := pair_split S E y
    have := b.price y
    have := b.deg y p.mem
    have := p.price
    have := degree_loss b.lin r.ne
    have := b.deg x r.mem
    omega
  by_cases h5 : 5 ≤ k
  · have hall (z) (hz : z ∈ rest S y x) :
        cost (rest S y x) (delete E y) z ≤ k ∧
        (cost (rest S y x) (delete E y) z = k →
          (rest S y x).card + deficit (rest S y x) (delete E y) z ≤
            2 * degree (delete E y) z + 2 ∧
          deficit (rest S y x) (delete E y) z + 2 ≤ pairs (rest S y x) (delete E y)) := by
      obtain ⟨hzy,hzs⟩ := mem_erase.mp (mem_erase.mp hz).2
      have ha := p.safe z hzs hzy
      have ub := (r.rise hz).2.1.resolve_right (fun h => by
        obtain ⟨e,hem,eq⟩ := h
        have := b'.big e hem
        simp [eq] at this)
      refine ⟨by omega,fun h => ?_⟩
      have ht := p.tie z hzs hzy (by omega)
      have := b.price z
      have := b'.price z
      have := degree_split E z y
      have := pair_split S E z
      omega
    exact Bridge.wins (q := k) ⟨b',r.odd',by omega,h5,he,b.after r.toTurn,
      fun z hz => (hall z hz).1,fun z hz => (hall z hz).2⟩
  · refine seven b' (by omega) (by omega) (b.after r.toTurn) (by omega) ?_
    intro v hv
    have := deficit_avoid (b.del y).lin r.hx (mem_erase.mp hv).1
    have := deficit_delete S E v y
    have := pair_split S E v
    unfold rest
    omega

theorem Start.play (b : Start S E q) (p : First S E q y i) : WinsLast S E := by
  by_contra hl
  obtain ⟨x,r⟩ := b.bad b.odd (by have := b.many; omega) hl p.mem
  obtain ⟨b',hk⟩ := b.next p r
  have := p.size
  exact r.loss (b.enter p r b' (k := weight (rest S y x) (delete E y) - (rest S y x).card)
    (by omega) (by omega))

end Enforcer
