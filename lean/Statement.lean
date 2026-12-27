import Mathlib.Data.Finset.Max

/-!
# Four edges at every vertex suffice for Enforcer: definitions and claims

This file uses only Mathlib. It has every definition needed to read the two
claims at the end. They are proved in `Enforcer.lean` by `minimumFour` and
`minimumThreeFails`.

The question (Galliot, Gledel and Parreau, Electronic Journal of Combinatorics
33(2), 2026, P2.33, Conjecture 36, page 25): "Let H be a linear hypergraph of
rank 3. There exists a constant d such that, if H has minimum degree d, then
Enforcer wins on H as last player."

A board is a finite set `S` of vertices with a finite set `E` of edges, which
are subsets of `S`. Edges form a set, so there are no repeated edges. Edges
with two, one or no vertices are allowed.
-/

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V]

/-! ## The game -/

/-- A finite set of edges. Each edge is a finite set of vertices. -/
abbrev Edges (V : Type*) := Finset (Finset V)

/-- The edges that avoid `x`. Avoider can no longer fill the others once
Enforcer has taken `x`. -/
def delete (E : Edges V) (x : V) : Edges V := E.filter (x ∉ ·)

/-- `Wins S E t` says that Enforcer can force a win. `S` is the set of
vertices still free and `E` the set of edges in which Enforcer has taken no
vertex. An edge keeps its original vertices during play, so Avoider has filled
an edge of `E` exactly when none of its vertices is free. It is Enforcer's turn
if `t` is `true` and Avoider's turn if `t` is `false`.

* `complete`: Avoider has filled an edge.
* `play`: Enforcer takes some free vertex `y` and wins from there.
* `reply`: a vertex is free, and Enforcer wins whichever one Avoider takes.

If no vertex is free and no edge is filled, no rule applies and Avoider has won. -/
inductive Wins : Finset V → Edges V → Bool → Prop
  | complete {S E t} (h : ∃ e ∈ E, Disjoint e S) : Wins S E t
  | play {S E y} (hy : y ∈ S) (h : Wins (S.erase y) (delete E y) false) :
      Wins S E true
  | reply {S E} (hs : S.Nonempty) (h : ∀ x ∈ S, Wins (S.erase x) E true) :
      Wins S E false

/-- Enforcer wins as last player. The last player moves first if the number
of vertices is odd and second if it is even. -/
def WinsLast (S : Finset V) (E : Edges V) := Wins S E (decide (S.card % 2 = 1))

/-! ## Linear hypergraphs and degrees -/

/-- Two edges that share two different vertices are equal. -/
def Linear (E : Edges V) :=
  ∀ ⦃e⦄, e ∈ E → ∀ ⦃f⦄, f ∈ E → ∀ ⦃x y : V⦄, x ≠ y →
    x ∈ e → y ∈ e → x ∈ f → y ∈ f → e = f

/-- The edges through `z`. -/
def star (E : Edges V) (z : V) : Edges V := E.filter (z ∈ ·)

/-- The number of edges through `z`. -/
def degree (E : Edges V) (z : V) := (star E z).card

/-! ## The claims -/

/-- Theorem 1, first part. On a finite linear hypergraph with at least one
vertex, edges of size at most three and at least four edges at every vertex,
Enforcer wins as last player. -/
def MinimumFour.{u} : Prop :=
  ∀ (V : Type u) [DecidableEq V] (S : Finset V) (E : Edges V),
    S.Nonempty → (∀ e ∈ E, e ⊆ S) → Linear E → (∀ e ∈ E, e.card ≤ 3) →
    (∀ x ∈ S, 4 ≤ degree E x) → WinsLast S E

/-- Theorem 1, second part. Some linear hypergraph with all edges of size
three has minimum degree exactly three, and Enforcer does not win it as last
player. -/
def MinimumThreeFails : Prop :=
  ∃ (S : Finset (Fin 13)) (E : Edges (Fin 13)), S.Nonempty ∧ (∀ e ∈ E, e ⊆ S) ∧
    Linear E ∧ (∀ e ∈ E, e.card = 3) ∧ (∀ x ∈ S, 3 ≤ degree E x) ∧
    (∃ x ∈ S, degree E x = 3) ∧ ¬WinsLast S E

end Enforcer
