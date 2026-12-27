import Enforcer.Middle

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}
  {x y z u v : V} {q : ℕ}

omit [DecidableEq V] in
lemma sum_lower {A : Finset V} {f : V → ℕ} {k : ℕ} (h : ∀ v ∈ A, k ≤ f v) :
    k * A.card ≤ ∑ v ∈ A, f v :=
  calc
    _ = ∑ _ ∈ A, k := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum h

/-- The position after a first round. A vertex at equality may miss
one neighbour, but there are at least two pairs away from it. -/
structure Bridge (S : Finset V) (E : Edges V) (q : ℕ) : Prop extends Board S E where
  odd : S.card % 2 = 1
  many : 7 ≤ S.card
  five : 5 ≤ q
  eq : weight S E = S.card + q
  deg : ∀ v ∈ S, 3 ≤ degree E v
  cap : ∀ v ∈ S, cost S E v ≤ q
  high : ∀ v ∈ S, cost S E v = q →
    S.card + deficit S E v ≤ 2 * degree E v + 2 ∧ deficit S E v + 2 ≤ pairs S E

lemma Bridge.four (b : Bridge S E q) (hz : z ∈ S) (he : cost S E z = q) :
    4 ≤ degree E z := by
  have := (b.high z hz he).1
  have := b.price z
  have := b.many
  have := b.five
  omega

/-- Erase an equality vertex. The sum of costs drops below three per
remaining vertex, so one has cost two on the smaller board. -/
lemma Bridge.find (b : Bridge S E q) (hz : z ∈ S) (he : cost S E z = q) :
    ∃ y ∈ S.erase z, cost (S.erase z) (delete E z) y ≤ 2 := by
  have := (b.high z hz he).2
  have := (b.del z).costs
  have := b.eq
  have := weight_delete S E z
  have := pair_split S E z
  have := card_erase_add_one hz
  by_contra! hh
  have := sum_lower hh
  omega

structure Pick (S : Finset V) (E : Edges V) (q : ℕ) (y : V) : Prop where
  mem : y ∈ S
  small : cost S E y ≤ 4
  least : ∀ x ∈ S, cost S E y ≤ cost S E x
  pair : ∀ x ∈ S, x ≠ y → link S E x y = 2 → cost S E x = q
  cover : cost S E y = 4 → (∃ z ∈ S, cost S E z = q) →
    ∃ v ∈ S, cost S E v = q ∧ link S E v y = 2

lemma Bridge.pick (b : Bridge S E q) (hl : ¬WinsLast S E) : ∃ y, Pick S E q y := by
  by_cases hm : ∃ y ∈ S, cost S E y ≤ 3
  · obtain ⟨y,hy,h⟩ := hm
    have := b.price y
    have := b.deg y hy
    refine ⟨y,hy,by omega,fun x hx => ?_,fun x _ hn hp => ?_,by intro; omega⟩
    · have := b.price x
      have := b.deg x hx
      omega
    · have := b.edge hn.symm
      rw [link_comm] at hp
      omega
  push Not at hm
  by_cases he : ∃ z ∈ S, cost S E z = q
  · obtain ⟨z,hz,he⟩ := he
    obtain ⟨y,hy,h⟩ := b.find hz he
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    have := cost_split S E y z
    have := b.edge hn
    have := hm y hy
    have := b.price y
    have := b.deg y hy
    have hp : link S E y z = 2 := by omega
    refine ⟨y,hy,by omega,fun x hx => by have := hm x hx; omega,?_,
      fun _ _ => ⟨z,hz,he,(link_comm ..).trans hp⟩⟩
    intro x hx hxy hpx
    by_cases hxz : x = z
    · exact hxz.symm ▸ he
    rw [link_comm] at hpx
    have := b.twoPairs hy hx hz hxy.symm hn hxz hpx hp
    omega
  push Not at he
  have hlt (v) (hv : v ∈ S) : cost S E v < q := by
    have := b.cap v hv
    have := he v hv
    omega
  have hq : q = 5 := by
    have := b.five
    by_contra hh
    exact hl (middle b.toBoard b.odd (by omega) b.eq (fun v hv => .inl (hlt v hv)))
  have ex : ∃ y ∈ S, deficit S E y = 0 := by
    by_contra! hh
    have e : ∑ v ∈ S, deficit S E v = S.card := by
      calc
        _ = ∑ _ ∈ S, 1 := sum_congr rfl fun v hv => by
          have := hlt v hv
          have := b.price v
          have := b.deg v hv
          have := hh v hv
          omega
        _ = _ := by simp
    have := b.twice
    have := b.odd
    omega
  obtain ⟨y,hy,h0⟩ := ex
  have := hlt y hy
  refine ⟨y,hy,by omega,fun x hx => by have := hm x hx; omega,?_,?_⟩
  · intro x _ hn hp
    rw [link_comm] at hp
    have := b.edge hn.symm
    omega
  · rintro _ ⟨z,hz,hc⟩
    exact (he z hz hc).elim

lemma Bridge.gain (b : Bridge S E q) (p : Pick S E q y) (r : Bad S E y x) :
    (rest S y x).card + q + 1 ≤ weight (rest S y x) (delete E y) := by
  have := r.gain
  have := r.card
  have := b.eq
  have := p.least x r.mem
  have := b.edge r.ne
  have := p.pair x r.mem r.ne
  have := p.small
  have := b.five
  by_cases h : link S E x y = 2
  · have := p.pair x r.mem r.ne h
    omega
  · omega

lemma Turn.singleton (r : Turn S E y x) (hs : Single (rest S y x) (delete E y) z) :
  1 ≤ deficit (S.erase y) (delete E y) x := by
  obtain ⟨e,hem,eq⟩ := hs
  obtain ⟨hem,hye⟩ := mem_delete.mp hem
  have hxe : x ∈ e := by
    by_contra hn
    unfold rest at eq
    rw [stay hn,stay hye] at eq
    have := r.big e hem
    simp [eq] at this
  have hh := shrink r.hx hxe
  change (e ∩ rest S y x).card + 1 = _ at hh
  rw [eq,card_singleton] at hh
  unfold deficit
  rw [← add_sum_erase _ _ (mem_star.mpr ⟨mem_delete.mpr ⟨hem,hye⟩,hxe⟩)]
  omega

lemma Bridge.live (b : Bridge S E q) (p : Pick S E q y) (r : Bad S E y x) :
    Board (rest S y x) (delete E y) := by
  rcases r.live with h|⟨z,hs⟩
  · exact h
  have a := b.gain p r
  have c := r.shortfall hs
  have d := (r.rise hs.mem).1
  obtain ⟨hzx,hz⟩ := mem_erase.mp hs.mem
  obtain ⟨hzy,hz⟩ := mem_erase.mp hz
  have := b.cap z hz
  have he : cost S E z = q := by omega
  have h0 : link S E z y = 0 := by omega
  have hx := r.singleton hs
  have := (b.del y).price x
  have := degree_split E x y
  have := cost_split S E x y
  have hcx := b.price x
  have hdx := b.deg x r.mem
  have h1 := b.edge r.ne
  have h2 := r.gain
  have h3 := r.card
  have h4 := b.eq
  have h5 := p.small
  have h6 := b.five
  have hxy : link S E x y ≠ 2 := by
    intro h
    have := p.pair x r.mem r.ne h
    have := b.four r.mem this
    omega
  obtain ⟨v,hv,hv1,hv2⟩ := p.cover (by omega) ⟨z,hz,he⟩
  have := b.four hv hv1
  have := r.tight hs (by omega) hv (by rintro rfl; omega) (by rintro rfl; omega)
    (by rintro rfl; omega)
  omega

theorem Bridge.wins (b : Bridge S E q) : WinsLast S E := by
  by_contra hl
  obtain ⟨y,p⟩ := b.pick hl
  obtain ⟨x,r⟩ := b.bad b.odd (by have := b.many; omega) hl p.mem
  have b' := b.live p r
  have := b.gain p r
  have := b.five
  refine r.loss (middle b' r.odd' (q := weight (rest S y x) (delete E y) - (rest S y x).card)
    (by omega) (by omega) ?_)
  intro z hz
  obtain ⟨hi,_⟩ := (r.rise hz).2
  rcases hi with hi|hs
  · obtain ⟨hzy,hzs⟩ := mem_erase.mp (mem_erase.mp hz).2
    have := b.cap z hzs
    by_cases h : cost S E z = q ∧ link S E z y = 0
    · have := (b.high z hzs h.1).1
      have := b.four hzs h.1
      have := b.edge hzy
      have := degree_split E z y
      have := b'.price z
      have := b.price z
      have := r.card
      omega
    · left; omega
  · obtain ⟨e,he,eq⟩ := hs
    have := b'.big e he
    simp [eq] at this

end Enforcer
