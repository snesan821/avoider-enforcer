import Enforcer.Links

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}
  {x y z u v : V} {q : ℕ}

/-- The two moves of a round, in order. -/
abbrev rest (S : Finset V) (y x : V) := (S.erase y).erase x

structure Turn (S : Finset V) (E : Edges V) (y x : V) : Prop extends Board S E where
  hy : y ∈ S
  hx : x ∈ S.erase y

lemma Turn.ne (r : Turn S E y x) : x ≠ y := (mem_erase.mp r.hx).1
lemma Turn.mem (r : Turn S E y x) : x ∈ S := (mem_erase.mp r.hx).2
lemma Turn.card (r : Turn S E y x) : (rest S y x).card + 2 = S.card := by
  have := card_erase_add_one r.hy
  have := card_erase_add_one r.hx
  unfold rest
  omega
lemma Turn.rank' (r : Turn S E y x) : RankThree (rest S y x) (delete E y) :=
  (r.del y).rank.mono (erase_subset ..) (Subset.refl _)

lemma Turn.gain (r : Turn S E y x) :
    weight (rest S y x) (delete E y) + cost S E y + link S E x y =
    weight S E + cost S E x := by
  unfold rest
  rw [weight_avoid (r.del y).rank r.hx]
  have := cost_split S E x y
  have := weight_delete S E y
  omega

lemma Turn.rise (r : Turn S E y x) (hz : z ∈ rest S y x) :
    cost (rest S y x) (delete E y) z + link S E z y ≤ cost S E z + 2 ∧
    (cost (rest S y x) (delete E y) z + link S E z y ≤ cost S E z + 1 ∨
      Single (rest S y x) (delete E y) z) ∧
    (cost S E z < cost (rest S y x) (delete E y) z + link S E z y →
      0 < link S E x z) := by
  obtain ⟨hn,hz'⟩ := mem_erase.mp hz
  have a := (r.del y).edge hn
  have b := cost_split S E z y
  have k := weight_avoid (((r.del y).sub (show star (delete E y) z ⊆ delete E y from
    filter_subset ..)).rank) r.hx
  change cost (rest S y x) (delete E y) z = cost (S.erase y) (delete E y) z +
    link (S.erase y) (delete E y) z x at k
  refine ⟨by omega, ?_, ?_⟩
  · by_cases he : link (S.erase y) (delete E y) z x = 2
    · rw [link_comm] at he
      exact .inr ((r.del y).shrinks r.hx hz' hn.symm he)
    · exact .inl (by omega)
  · intro hi
    have c : meet (delete E y) z x ≤ meet E z x := by
      unfold meet
      rw [star_delete]
      exact degree_delete ..
    rw [link_comm]
    have := r.edge hn
    omega

lemma Turn.threat (r : Turn S E y x) (hz : z ∈ S) (hzy : z ≠ y) (hxz : x ≠ z)
    (hp : link S E x z = 2) : Single (rest S y x) (delete E y) z :=
  (r.del y).shrinks r.hx (mem_erase.mpr ⟨hzy,hz⟩) hxz
    (r.still r.hy r.hx (mem_erase.mpr ⟨hzy,hz⟩) hxz hp)

lemma Turn.newPairs (r : Turn S E y x) :
    pairs (rest S y x) (delete E y) = pairs (S.erase y) (delete E y) +
      degree (delete E y) x := by
  unfold pairs
  calc
    _ = ∑ e ∈ delete E y, ((3 - (e ∩ S.erase y).card) + if x ∈ e then 1 else 0) := by
      refine sum_congr rfl fun e he => ?_
      by_cases hx : x ∈ e
      · have := shrink r.hx hx
        have := (r.del y).rank e he
        simp only [hx, ↓reduceIte,rest]
        omega
      · simp [rest,hx,stay hx]
    _ = _ := by simp [sum_add_distrib,degree,star]

/-- A failed strategy for Enforcer gives a losing reply to every first move. -/
structure Bad (S : Finset V) (E : Edges V) (y x : V) : Prop extends Turn S E y x where
  odd : S.card % 2 = 1
  loss : ¬WinsLast (rest S y x) (delete E y)

lemma Board.bad (b : Board S E) (ho : S.card % 2 = 1) (hn : 1 < S.card)
    (h : ¬WinsLast S E) (hy : y ∈ S) : ∃ x, Bad S E y x := by
  by_contra hh
  apply h
  simp only [WinsLast,ho,decide_true]
  have := card_erase_add_one hy
  refine .play hy (.reply (card_pos.mp (by omega)) fun x hx => ?_)
  have he := card_erase_add_one hx
  have o : (rest S y x).card % 2 = 1 := by unfold rest; omega
  have w : WinsLast (rest S y x) (delete E y) := by
    by_contra hw
    exact hh ⟨x,⟨⟨b,hy,hx⟩,ho,hw⟩⟩
  simpa only [WinsLast,o,decide_true] using w

lemma Bad.odd' (r : Bad S E y x) : (rest S y x).card % 2 = 1 := by
  have := r.card
  have := r.odd
  omega

lemma Bad.live (r : Bad S E y x) :
    Board (rest S y x) (delete E y) ∨ ∃ z, Single (rest S y x) (delete E y) z := by
  rcases large_or_small (rest S y x) (delete E y) with h | h | h
  · exact .inl ⟨(r.del y).lin,r.rank',h⟩
  · exact False.elim (r.loss (.complete h))
  · exact .inr h

end Enforcer
