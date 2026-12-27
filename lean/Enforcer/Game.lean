import Statement
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! First facts about the game of `Statement`: a singleton target can be
left for the last move. -/

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V]

/-- The other order, used after reserving one vertex for the final move. -/
def WinsAgainstLast (S : Finset V) (E : Edges V) := Wins S E (decide (S.card % 2 = 0))

def Single (S : Finset V) (E : Edges V) (z : V) :=
  ∃ e ∈ E, e ∩ S = {z}

variable {S : Finset V} {E : Edges V} {z : V}

lemma Single.mem (h : Single S E z) : z ∈ S := by
  obtain ⟨e, _, he⟩ := h
  exact (mem_inter.mp (show z ∈ e ∩ S from he.symm ▸ mem_singleton_self z)).2

lemma Single.lost (h : Single S E z) : Wins (S.erase z) E true := by
  obtain ⟨e, he, eq⟩ := h
  refine .complete ⟨e, he, disjoint_left.mpr ?_⟩
  intro v hv hvs
  obtain ⟨hne, hvS⟩ := mem_erase.mp hvs
  exact hne (mem_singleton.mp (eq ▸ mem_inter.mpr ⟨hv, hvS⟩ : v ∈ ({z} : Finset V)))

lemma Single.stays (h : Single S E z) {x : V} (hx : x ∈ S) (hne : x ≠ z) :
    Single (S.erase x) (delete E x) z ∧ Single (S.erase x) E z := by
  obtain ⟨e, he, eq⟩ := h
  have hxe : x ∉ e := fun hh => hne (mem_singleton.mp (eq ▸ mem_inter.mpr ⟨hh, hx⟩ :
    x ∈ ({z} : Finset V)))
  have eq' : e ∩ S.erase x = {z} := by
    ext v
    have hiff : v ∈ e ∧ v ∈ S ↔ v = z := by
      rw [← mem_inter, eq, mem_singleton]
    simp only [mem_inter, mem_erase, mem_singleton]
    exact ⟨fun ⟨a, _, b⟩ => hiff.mp ⟨a, b⟩, by
      rintro rfl
      exact ⟨(hiff.mpr rfl).1, hne.symm, (hiff.mpr rfl).2⟩⟩
  exact ⟨⟨e, mem_filter.mpr ⟨he, hxe⟩, eq'⟩, ⟨e, he, eq'⟩⟩

/-- When Avoider moves last, Enforcer just leaves the singleton alone. -/
theorem Single.againstLast {S : Finset V} {E : Edges V} (h : Single S E z) : WinsAgainstLast S E := by
  have hz := h.mem
  have hp := card_pos.mpr (show S.Nonempty from ⟨z, hz⟩)
  unfold WinsAgainstLast
  by_cases he : S.card % 2 = 0
  · simp only [he, decide_true]
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (S.erase z).card by rw [card_erase_of_mem hz]; omega)
    obtain ⟨hne, hyS⟩ := mem_erase.mp hy
    refine .play hyS ?_
    have ih := (h.stays hyS hne).1.againstLast
    have ht : (S.erase y).card % 2 ≠ 0 := by rw [card_erase_of_mem hyS]; omega
    simpa [WinsAgainstLast, ht] using ih
  · simp only [he, decide_false]
    refine .reply ⟨z, hz⟩ fun x hx => ?_
    by_cases hxz : x = z
    · subst x
      exact h.lost
    have ih := (h.stays hx hxz).2.againstLast
    have ht : (S.erase x).card % 2 = 0 := by rw [card_erase_of_mem hx]; omega
    simpa [WinsAgainstLast, ht] using ih
termination_by S.card
decreasing_by all_goals exact card_erase_lt_of_mem (by assumption)

lemma delete_comm (E : Edges V) (x z : V) :
    delete (delete E z) x = delete (delete E x) z := by
  ext e
  simp [delete, and_comm, and_left_comm]

/-- Ignore edges through z and simulate the smaller game, with z as a
spare last move. Taking z early loses immediately for Avoider. -/
lemma reserve {t : Bool} (h : Single S E z)
    (w : Wins (S.erase z) (delete E z) t) : Wins S E t := by
  generalize hs : S.erase z = T, he : delete E z = F at w
  induction w generalizing S E with
  | complete doneEdge =>
    obtain ⟨e, hem, hd⟩ := doneEdge
    subst_vars
    obtain ⟨heE, hze⟩ := mem_filter.mp hem
    refine .complete ⟨e, heE, disjoint_left.mpr ?_⟩
    intro v hv hvS
    have hvz : v ≠ z := by rintro rfl; contradiction
    exact disjoint_left.mp hd hv (mem_erase.mpr ⟨hvz, hvS⟩)
  | @play T F y hy _ ih =>
    subst_vars
    obtain ⟨hne, hys⟩ := mem_erase.mp hy
    exact .play hys (ih (h.stays hys hne).1 (erase_right_comm ..) (delete_comm ..))
  | reply _ _ ih =>
    subst_vars
    refine .reply ⟨z, h.mem⟩ fun x hx => ?_
    by_cases hne : x = z
    · subst x
      exact h.lost
    exact ih x (mem_erase.mpr ⟨hne, hx⟩) (h.stays hx hne).2 (erase_right_comm ..) rfl

theorem Single.reserveLast (h : Single S E z)
    (w : WinsAgainstLast (S.erase z) (delete E z)) : WinsLast S E := by
  have hp := card_pos.mpr (show S.Nonempty from ⟨z, h.mem⟩)
  have ht : (S.erase z).card % 2 = 0 ↔ S.card % 2 = 1 := by
    rw [card_erase_of_mem h.mem]; omega
  unfold WinsAgainstLast at w
  simp only [ht] at w
  exact reserve h w

theorem twoSingles {x : V} (hx : Single S E x) (hz : Single S E z)
    (hne : x ≠ z) : WinsLast S E :=
  hz.reserveLast (hx.stays hz.mem hne.symm).1.againstLast

end Enforcer
