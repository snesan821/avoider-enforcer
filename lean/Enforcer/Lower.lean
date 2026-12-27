import Enforcer.Weights

/-! The two prisms in Figure 9 of Galliot, Gledel and Parreau (2026).
Avoider plays second locally in each prism, with a spare vertex for
Enforcer's extra turn. -/

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S T : Finset V} {E F : Edges V}

/-- Avoider can answer every Enforcer move, ending with no surviving edge. -/
def Safe : ℕ → Finset V → Edges V → Prop
  | 0, S, E => S = ∅ ∧ E = ∅
  | n+1, S, E => S.Nonempty ∧ ∀ y ∈ S, ∃ x ∈ S.erase y,
      Safe n ((S.erase y).erase x) (delete E y)

variable {n m : ℕ}

lemma Safe.clear (h : Safe n S E) : ∀ e ∈ E, ¬Disjoint e S := by
  induction n generalizing S E with
  | zero => simp [(show E = ∅ from h.2)]
  | succ n ih =>
    intro e he hd
    obtain ⟨y, hy⟩ := h.1
    obtain ⟨x, _, hh⟩ := h.2 y hy
    have he' : e ∈ delete E y := mem_delete.mpr ⟨he, disjoint_right.mp hd hy⟩
    exact ih hh e he' (hd.mono_right ((erase_subset ..).trans (erase_subset ..)))

lemma Safe.subset (h : Safe n S E) (hf : F ⊆ E) : Safe n S F := by
  induction n generalizing S E F with
  | zero => exact ⟨h.1, subset_empty.mp (h.2 ▸ hf)⟩
  | succ n ih =>
    refine ⟨h.1, fun y hy => ?_⟩
    obtain ⟨x, hx, hh⟩ := h.2 y hy
    exact ⟨x, hx, ih hh (filter_subset_filter _ hf)⟩

lemma Safe.union {n m : ℕ} {S T : Finset V} {E F : Edges V}
    (h : Safe n S E) (k : Safe m T F) (hd : Disjoint S T) :
    Safe (n+m) (S ∪ T) (E ∪ F) := by
  cases n with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    simpa using k
  | succ n =>
    cases m with
    | zero =>
      obtain ⟨rfl,rfl⟩ := k
      simpa using h
    | succ m =>
      refine ⟨h.1.mono subset_union_left, fun y hy => ?_⟩
      rcases mem_union.mp hy with hy | hy
      · obtain ⟨x, hx, hh⟩ := h.2 y hy
        have hxs := (mem_erase.mp hx).2
        have sub := (erase_subset x (S.erase y)).trans (erase_subset y S)
        refine ⟨x, mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_left _ hxs⟩, ?_⟩
        rw [erase_union_distrib, erase_union_distrib,
          erase_eq_of_notMem (disjoint_left.mp hd hy), erase_eq_of_notMem (disjoint_left.mp hd hxs)]
        change Safe (n.succ + m) _ _
        rw [Nat.succ_add]
        apply (Safe.union hh k (hd.mono_left sub)).subset
        intro e he
        simp only [mem_delete, mem_union] at he ⊢
        exact he.1.imp_left (fun a => ⟨a, he.2⟩)
      · obtain ⟨x, hx, hh⟩ := k.2 y hy
        have hxt := (mem_erase.mp hx).2
        have sub := (erase_subset x (T.erase y)).trans (erase_subset y T)
        refine ⟨x, mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_union_right _ hxt⟩, ?_⟩
        rw [erase_union_distrib, erase_union_distrib,
          erase_eq_of_notMem (disjoint_right.mp hd hy), erase_eq_of_notMem (disjoint_right.mp hd hxt)]
        apply (Safe.union h hh (hd.mono_right sub)).subset
        intro e he
        simp only [mem_delete, mem_union] at he ⊢
        exact he.1.imp_right (fun a => ⟨a, he.2⟩)
termination_by n + m

lemma Wins.answer (h : Wins S E false) {x : V} (hx : x ∈ S) : Wins (S.erase x) E true := by
  cases h with
  | complete h =>
    obtain ⟨e, he, hd⟩ := h
    exact .complete ⟨e, he, hd.mono_right (erase_subset ..)⟩
  | reply _ h => exact h x hx

/-- If Enforcer picks the spare, pretend he picked y instead and let y
become the new spare. Any edge outside the simulation contains the spare. -/
theorem Safe.spare {z : V} (h : Safe n S E) (hz : z ∉ S)
    (hf : delete F z ⊆ E) : ¬Wins (insert z S) F true := by
  induction n generalizing S E F z with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    intro w
    cases w with
    | complete h =>
      obtain ⟨e, he, hd⟩ := h
      have := hf (mem_delete.mpr ⟨he, disjoint_right.mp hd (mem_insert_self ..)⟩)
      simp at this
    | @play _ _ y hy w =>
      simp at hy
      subst y
      rw [erase_insert hz, subset_empty.mp hf] at w
      cases w <;> simp_all
  | succ n ih =>
    intro w
    cases w with
    | complete doneEdge =>
      obtain ⟨e, he, hd⟩ := doneEdge
      exact h.clear e (hf (mem_delete.mpr ⟨he, disjoint_right.mp hd (mem_insert_self ..)⟩))
        (hd.mono_right (subset_insert ..))
    | @play _ _ y hy w =>
      rcases mem_insert.mp hy with rfl | hy
      · obtain ⟨v, hv⟩ := h.1
        obtain ⟨x, hx, hh⟩ := h.2 v hv
        rw [erase_insert hz] at w
        have w' := w.answer (mem_erase.mp hx).2
        have hv' := mem_erase.mpr ⟨(mem_erase.mp hx).1.symm, hv⟩
        rw [← insert_erase hv', erase_right_comm] at w'
        exact ih hh (fun hv => notMem_erase _ _ (mem_erase.mp hv).2)
          (filter_subset_filter _ hf) w'
      · obtain ⟨x, hx, hh⟩ := h.2 y hy
        have hyz : y ≠ z := by rintro rfl; contradiction
        have hxz : x ≠ z := by rintro rfl; exact hz (mem_erase.mp hx).2
        rw [erase_insert_of_ne hyz.symm] at w
        have w' := w.answer (mem_insert_of_mem hx)
        rw [erase_insert_of_ne hxz.symm] at w'
        apply ih hh (fun h => hz (mem_erase.mp (mem_erase.mp h).2).2) _ w'
        rw [delete_comm]
        exact filter_subset_filter _ hf

namespace FigureNine

abbrev Point := Fin 13
def left : Finset Point := {0,1,2,3,4,5}
def right : Finset Point := {6,7,8,9,10,11}
def prism : Edges Point := {{0,2,3}, {0,4,5}, {1,2,4}, {1,3,5}}
def other : Edges Point := {{6,8,9}, {6,10,11}, {7,8,10}, {7,9,11}}
def vertices := insert (12 : Point) (left ∪ right)
def edges := (prism ∪ other) ∪
  {{0,6,12}, {1,7,12}, {2,8,12}, {3,9,12}, {4,10,12}, {5,11,12}}

set_option maxHeartbeats 1500000 in
lemma safeLeft : Safe 3 left prism := by
  simp only [Safe]
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma safeRight : Safe 3 right other := by
  simp only [Safe]
  decide +kernel

theorem loses : ¬WinsLast vertices edges := by
  have h := safeLeft.union safeRight (by decide)
  have ht : decide (vertices.card % 2 = 1) = true := by decide
  unfold WinsLast
  rw [ht]
  exact h.spare (z := 12) (by decide) (by decide)

set_option maxHeartbeats 1500000 in
theorem linear : Linear edges := by
  have test : ∀ e ∈ edges, ∀ f ∈ edges, e = f ∨ (e ∩ f).card ≤ 1 := by decide +kernel
  intro e he f hf x y hn hxe hye hxf hyf
  rcases test e he f hf with h | h
  · exact h
  · exact False.elim (hn (card_le_one.mp h x (mem_inter.mpr ⟨hxe, hxf⟩)
      y (mem_inter.mpr ⟨hye, hyf⟩)))

set_option maxHeartbeats 1500000 in
theorem minimumThreeFails :
    vertices.Nonempty ∧ (∀ e ∈ edges, e ⊆ vertices) ∧ Linear edges ∧
    (∀ e ∈ edges, e.card = 3) ∧ (∀ x ∈ vertices, 3 ≤ degree edges x) ∧
    degree edges 0 = 3 ∧ ¬WinsLast vertices edges :=
  ⟨by decide, by decide +kernel, linear, by decide, by decide +kernel, by decide, loses⟩

/-- One prism with a spare vertex, joined by three triples: the Fano plane.
Seven vertices are already enough for Avoider at degree three. -/
def fano : Edges Point := prism ∪ {{0,1,12}, {2,5,12}, {3,4,12}}

theorem fanoLoses : ¬WinsLast (insert (12 : Point) left) fano := by
  have ht : decide ((insert (12 : Point) left).card % 2 = 1) = true := by decide
  unfold WinsLast
  rw [ht]
  exact safeLeft.spare (z := 12) (by decide) (by decide)

end FigureNine
end Enforcer
