import Enforcer.Equality

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}
  {x y z u v : V} {q : ℕ}

/-- A hypothetical failure of the induction. The upper bound allows
equality at a vertex of degree at least four meeting every other vertex. -/
structure Failure (S : Finset V) (E : Edges V) (q : ℕ) : Prop extends Board S E where
  odd : S.card % 2 = 1
  six : 6 ≤ q
  eq : weight S E = S.card + q
  cap : ∀ z ∈ S, cost S E z ≤ q
  full : ∀ z ∈ S, cost S E z = q → 4 ≤ degree E z ∧
    ∀ y ∈ S, z ≠ y → 0 < link S E z y
  reply : ∀ y ∈ S, ∃ x, Bad S E y x
  smaller : ∀ y x, Bad S E y x → Board (rest S y x) (delete E y) →
    ∀ k, 6 ≤ k → weight (rest S y x) (delete E y) = (rest S y x).card + k →
    ∃ z ∈ rest S y x, k ≤ cost (rest S y x) (delete E y) z

lemma Failure.offset (f : Failure S E q) (hz : z ∈ S) (hy : y ∈ S) (hn : z ≠ y) :
    cost S E z + 1 ≤ q + link S E z y := by
  have := f.cap z hz
  by_cases he : cost S E z = q
  · have := (f.full z hz he).2 y hy hn
    omega
  · omega

/-- Against a move of no greater cost there must be a third vertex
whose cost rises. The edge to the reply is a pair. -/
lemma Failure.equal (f : Failure S E q) (r : Bad S E y x) (hle : cost S E y ≤ cost S E x) :
    cost S E x = cost S E y ∧ link S E x y = 2 ∧ 3 ≤ cost S E y ∧
    ∃ z ∈ rest S y x, cost S E z + 1 = q + link S E z y := by
  have a := f.edge r.ne
  have g := r.gain
  have c := r.card
  have e := f.eq
  have hq := f.six
  have ex : ∃ z ∈ rest S y x,
      weight (rest S y x) (delete E y) + link S E z y ≤
      (rest S y x).card + cost S E z + 1 ∧ 0 < link S E x z := by
    rcases r.live with b|⟨z,hs⟩
    · obtain ⟨z,hz,hk⟩ := f.smaller y x r b
        (weight (rest S y x) (delete E y) - (rest S y x).card) (by omega) (by omega)
      obtain ⟨_,hi,hr⟩ := r.rise hz
      have hm := mem_erase.mp (mem_erase.mp hz).2
      have := f.offset hm.2 r.hy hm.1
      rcases hi with hi|hs
      · exact ⟨z,hz,by omega,hr (by omega)⟩
      · obtain ⟨e,he,eq⟩ := hs
        have := b.big e he
        simp [eq] at this
    · have hz := hs.mem
      have := r.shortfall hs
      obtain ⟨hi,_,hr⟩ := r.rise hz
      have hm := mem_erase.mp (mem_erase.mp hz).2
      have := f.offset hm.2 r.hy hm.1
      exact ⟨z,hz,by omega,hr (by omega)⟩
  obtain ⟨z,hz,hi,hpos⟩ := ex
  obtain ⟨hzx,hz'⟩ := mem_erase.mp hz
  obtain ⟨hzy,hzs⟩ := mem_erase.mp hz'
  have := f.offset hzs r.hy hzy
  have hp : link S E x y = 2 := by omega
  have := f.isolated r.mem r.hy hzs r.ne hzx.symm hzy.symm hp hpos
  exact ⟨by omega,hp,by omega,z,hz,by omega⟩

/-- A cheaper reply with its own mate, or a reply with a second
same-cost mate, nearly pays for that singleton on its own. -/
lemma Failure.other (f : Failure S E q) (r : Bad S E y x)
    (hy : cost S E y < q) (hz : z ∈ S) (hn : z ≠ y) (hxz : x ≠ z)
    (hp : link S E x z = 2) (he : cost S E z = cost S E x) :
    cost S E y + 1 = q ∧ link S E x y = 2 ∧ link S E z y = 0 ∧
    ∀ v ∈ S, v ≠ y → v ≠ x → v ≠ z → degree E v ≤ 3 := by
  have hs := r.threat hz hn hxz hp
  have := r.shortfall hs
  have := (r.rise hs.mem).1
  have := f.edge r.ne
  have := r.card
  have := r.gain
  have := f.eq
  exact ⟨by omega,by omega,by omega,fun _ => r.tight hs (by omega)⟩

/-- Below the critical cost, the reply must be an equal-cost mate.
A full vertex lets us include the critical cost as well. -/
def Low (S : Finset V) (E : Edges V) (q : ℕ) (y : V) :=
  cost S E y < q ∧ (cost S E y + 1 = q → ∃ v ∈ S, cost S E v = q)

lemma Failure.exclude (f : Failure S E q) (r : Bad S E y x) (hy : Low S E q y)
    (hle : cost S E x ≤ cost S E y) (hz : z ∈ S) (hn : z ≠ y) (hxz : x ≠ z)
    (hp : link S E x z = 2) (he : cost S E z = cost S E x) : False := by
  obtain ⟨hc,_,_,hd⟩ := f.other r hy.1 hz hn hxz hp he
  obtain ⟨v,hv,hq⟩ := hy.2 hc
  have := (f.full v hv hq).1
  have := hd v hv (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)
  omega

lemma Failure.forced (f : Failure S E q) {x y : V} (r : Bad S E y x) (hy : Low S E q y) :
    cost S E x = cost S E y ∧ link S E x y = 2 ∧ 3 ≤ cost S E y ∧
    ∃ z ∈ rest S y x, cost S E z + 1 = q + link S E z y := by
  apply f.equal r
  by_contra! h
  have := hy.1
  obtain ⟨z,rz⟩ := f.reply x r.mem
  obtain ⟨he,hp,_⟩ := f.forced rz ⟨by omega,by intro; omega⟩
  rw [link_comm] at hp
  exact f.exclude r hy h.le rz.mem (by rintro rfl; omega) rz.ne.symm hp he
termination_by cost S E y
decreasing_by omega

lemma Failure.matched (f : Failure S E q) (hy : y ∈ S) (h : Low S E q y) :
    ∃ x ∈ S, x ≠ y ∧ cost S E x = cost S E y ∧ link S E x y = 2 ∧
      ∀ z ∈ S, z ≠ y → cost S E z = cost S E y → link S E z y = 2 → z = x := by
  obtain ⟨x,r⟩ := f.reply y hy
  obtain ⟨he,hp,_⟩ := f.forced r h
  refine ⟨x,r.mem,r.ne,he,hp,?_⟩
  have hx : Low S E q x := by unfold Low; rw [he]; exact h
  obtain ⟨u,ru⟩ := f.reply x r.mem
  obtain ⟨heu,hpu,_⟩ := f.forced ru hx
  have hu : u = y := by
    by_contra hn
    rw [link_comm] at hpu
    exact f.exclude r h he.le ru.mem hn ru.ne.symm hpu heu
  subst u
  intro z hz hn hez hpz
  by_contra hne
  rw [link_comm] at hpz
  exact f.exclude ru hx he.ge hz hne hn.symm hpz hez

end Enforcer
