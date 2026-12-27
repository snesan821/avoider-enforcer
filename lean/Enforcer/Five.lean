import Enforcer.Counts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Enforcer as last player on a finite linear hypergraph of rank at most three

S is a finite nonempty set of vertices. E is a finite set of subsets of S,
with no repeated edges. Linear forbids two distinct edges from sharing two
distinct vertices. Degree counts incident edges. See Game for the rules,
including the empty-edge convention, alternating turns and last move.
-/

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}

lemma incidence_bound (hr : RankThree S E) (z : V) :
    (∑ x ∈ S, degree E x) + 4 * deficit S E z ≤ 3 * weight S E := by
  rw [incidence]
  have hd : deficit S E z ≤ ∑ e ∈ E, (3 - (e ∩ S).card) :=
    sum_le_sum_of_subset (filter_subset ..)
  refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hd) _) ?_
  unfold weight
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have h := hr e he
  unfold value
  generalize (e ∩ S).card = k at *
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

/-- Average degree at least five suffices, even with small edges. -/
theorem averageFive (hs : S.Nonempty) (board : ∀ e ∈ E, e ⊆ S)
    (hl : Linear E) (rank : ∀ e ∈ E, e.card ≤ 3)
    (hd : 5 * S.card ≤ ∑ x ∈ S, degree E x) : WinsLast S E := by
  have hr : RankThree S E := fun e he => (card_le_card inter_subset_left).trans (rank e he)
  have hu : UniqueSingles S E := by
    intro z e he eq f hf eq'
    rw [inter_eq_left.mpr (board e he)] at eq
    rw [inter_eq_left.mpr (board f hf)] at eq'
    exact eq.trans eq'.symm
  exact Enough.wins ⟨hs, fun z _ =>
    .inr ((Nat.add_le_add_right hd _).trans (incidence_bound hr z))⟩ hr hl hu

theorem minimumFive (hs : S.Nonempty) (board : ∀ e ∈ E, e ⊆ S)
    (hl : Linear E) (rank : ∀ e ∈ E, e.card ≤ 3) (hd : ∀ x ∈ S, 5 ≤ degree E x) :
    WinsLast S E := by
  apply averageFive hs board hl rank
  calc
    _ = ∑ _ ∈ S, 5 := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum hd

/-- The original minimum-degree-six claim, with both parities. -/
theorem minimumSix (hs : S.Nonempty) (board : ∀ e ∈ E, e ⊆ S)
    (hl : Linear E) (rank : ∀ e ∈ E, e.card ≤ 3) (hd : ∀ x ∈ S, 6 ≤ degree E x) :
    WinsLast S E :=
  minimumFive hs board hl rank fun x hx => Nat.le_trans (by decide) (hd x hx)

end Enforcer
