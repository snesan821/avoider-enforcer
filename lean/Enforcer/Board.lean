import Enforcer.Five

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}
  {x y z u v : V} {q : ℕ}

/-- Only pairs and triples remain. Edge labels need not be subsets of S. -/
structure Board (S : Finset V) (E : Edges V) : Prop where
  lin : Linear E
  rank : RankThree S E
  big : Large S E

def pairs (S : Finset V) (E : Edges V) := ∑ e ∈ E, (3 - (e ∩ S).card)
def meet (E : Edges V) (x y : V) := degree (star E x) y
def link (S : Finset V) (E : Edges V) (x y : V) := cost S (star E x) y

lemma Board.sub {F : Edges V} (h : Board S E) (hs : F ⊆ E) : Board S F :=
  ⟨h.lin.subset hs, h.rank.mono (Subset.refl _) hs, fun e he => h.big e (hs he)⟩

lemma Board.del (h : Board S E) (y : V) : Board (S.erase y) (delete E y) :=
  ⟨h.lin.subset (filter_subset ..), h.rank.mono (erase_subset ..) (filter_subset ..),
   h.big.delete y⟩

lemma star_comm (E : Edges V) (x y : V) : star (star E x) y = star (star E y) x := by
  ext; simp [and_right_comm]

lemma link_comm (S : Finset V) (E : Edges V) (x y : V) : link S E x y = link S E y x := by
  unfold link cost
  rw [star_comm]

lemma degree_split (E : Edges V) (x y : V) :
    degree (delete E y) x + meet E x y = degree E x := by
  unfold degree meet
  rw [star_delete, Nat.add_comm]
  exact card_filter_add_card_filter_not ..

lemma cost_split (S : Finset V) (E : Edges V) (x y : V) :
    cost (S.erase y) (delete E y) x + link S E x y = cost S E x := by
  rw [Nat.add_comm]
  unfold link cost
  rw [star_delete]
  exact weight_delete S (star E x) y

lemma pair_split (S : Finset V) (E : Edges V) (z : V) :
    pairs (S.erase z) (delete E z) + deficit S E z = pairs S E := by
  have h : pairs (S.erase z) (delete E z) = pairs S (delete E z) :=
    sum_congr rfl fun _ he => by rw [stay (mem_delete.mp he).2]
  rw [h, Nat.add_comm]
  exact sum_filter_add_sum_filter_not E (z ∈ ·) (fun e => 3 - (e ∩ S).card)

lemma Board.val (h : Board S E) {e : Finset V} (he : e ∈ E) :
    value S e = 1 + (3 - (e ∩ S).card) := by
  have := h.big e he
  have := h.rank e he
  unfold value
  rcases (show (e ∩ S).card = 2 ∨ (e ∩ S).card = 3 by omega) with a|a <;> rw [a] <;> decide

lemma Board.price (h : Board S E) (x : V) :
    Enforcer.cost S E x = degree E x + deficit S E x := by
  unfold Enforcer.cost weight deficit degree
  exact Eq.trans (sum_congr rfl (fun _ he => h.val (mem_star.mp he).1))
    (by simp [sum_add_distrib])

lemma Board.def_le (h : Board S E) (x : V) : deficit S E x ≤ degree E x := by
  calc
    _ ≤ ∑ _ ∈ star E x, 1 := sum_le_sum fun e he => by
      have := h.big e (mem_star.mp he).1
      omega
    _ = _ := by simp [degree]

lemma Board.edge (h : Board S E) (hn : x ≠ y) :
    meet E x y ≤ 1 ∧ meet E x y ≤ link S E x y ∧
    link S E x y ≤ 2 * meet E x y ∧ link S E x y ≤ meet E x y + deficit S E x := by
  have k := h.sub (show star E x ⊆ E from filter_subset ..)
  have a := k.price y
  have b := k.def_le y
  have c : deficit S (star E x) y ≤ deficit S E x :=
    sum_le_sum_of_subset (filter_subset ..)
  unfold meet link
  exact ⟨h.lin.shared hn, by omega, by omega, by omega⟩

lemma double_sum (S : Finset V) (E : Edges V) (f : Finset V → ℕ) :
    ∑ x ∈ S, ∑ e ∈ star E x, f e = ∑ e ∈ E, (e ∩ S).card * f e := by
  unfold star
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter, show S.filter (· ∈ e) = e ∩ S by ext; simp [and_comm]]
  simp

lemma Board.total (h : Board S E) :
    (∑ x ∈ S, degree E x) + 4 * pairs S E = 3 * weight S E := by
  unfold pairs weight
  rw [incidence, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rw [h.val he]
  have := h.rank e he
  omega

lemma Board.twice (h : Board S E) :
    ∑ x ∈ S, deficit S E x = 2 * pairs S E := by
  unfold deficit pairs
  rw [double_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have := h.big e he
  have := h.rank e he
  rcases (show (e ∩ S).card = 2 ∨ (e ∩ S).card = 3 by omega) with a|a <;> rw [a]; decide

lemma Board.costs (h : Board S E) :
    (∑ x ∈ S, cost S E x) + 2 * pairs S E = 3 * weight S E := by
  simp only [h.price, sum_add_distrib, h.twice]
  have := h.total
  omega

lemma Board.budget (h : Board S E) :
    (∑ x ∈ S, (cost S E x + deficit S E x)) = 3 * weight S E := by
  rw [sum_add_distrib, h.twice, h.costs]

lemma Board.fan (h : Board S E) (hz : z ∈ S) :
    (∑ v ∈ S.erase z, meet E z v) + deficit S E z = 2 * degree E z := by
  unfold meet deficit
  rw [incidence, ← sum_add_distrib]
  calc
    _ = ∑ _ ∈ star E z, 2 := sum_congr rfl fun e he => by
      have := shrink hz (mem_star.mp he).2
      have := h.rank e (mem_star.mp he).1
      omega
    _ = _ := by simp [degree, Nat.mul_comm]

lemma Board.miss (h : Board S E) (hz : z ∈ S) (hy : y ∈ S) (hn : z ≠ y)
    (hm : link S E z y = 0) : 2 * degree E z + 2 ≤ S.card + deficit S E z := by
  have h0 : meet E z y = 0 := Nat.eq_zero_of_le_zero ((h.edge hn).2.1.trans_eq hm)
  have hy' := mem_erase.mpr ⟨hn.symm,hy⟩
  have a := h.fan hz
  rw [← add_sum_erase _ _ hy', h0] at a
  have b : (∑ v ∈ (S.erase z).erase y, meet E z v) ≤ ((S.erase z).erase y).card := by
    simpa using (sum_le_sum (s := (S.erase z).erase y) (f := meet E z) (g := fun _ => 1)
      fun v hv => (h.edge (mem_erase.mp (mem_erase.mp hv).2).1.symm).1)
  have := card_erase_add_one hz
  have := card_erase_add_one hy'
  omega

end Enforcer
