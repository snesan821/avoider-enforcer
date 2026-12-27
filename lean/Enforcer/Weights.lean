import Enforcer.Game

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V]

def RankThree (S : Finset V) (E : Edges V) := ∀ e ∈ E, (e ∩ S).card ≤ 3
def Large (S : Finset V) (E : Edges V) := ∀ e ∈ E, 2 ≤ (e ∩ S).card

/-- A live triple counts once, a pair twice, a singleton four times.
The value on empty targets is immaterial because play has already ended. -/
def value (S e : Finset V) := 2 ^ (3 - (e ∩ S).card)
def weight (S : Finset V) (E : Edges V) := ∑ e ∈ E, value S e
def cost (S : Finset V) (E : Edges V) (x : V) := weight S (star E x)

/-- At a fixed vertex, count one per pair and two per singleton. -/
def deficit (S : Finset V) (E : Edges V) (z : V) :=
  ∑ e ∈ star E z, (3 - (e ∩ S).card)

variable {S : Finset V} {E : Edges V} {x y z : V}

@[simp] lemma mem_star {e : Finset V} : e ∈ star E z ↔ e ∈ E ∧ z ∈ e := mem_filter
@[simp] lemma mem_delete {e : Finset V} : e ∈ delete E z ↔ e ∈ E ∧ z ∉ e := mem_filter

omit [DecidableEq V] in
lemma Linear.subset {F : Edges V} (h : Linear E) (hs : F ⊆ E) : Linear F :=
  fun _ he _ hf => h (hs he) (hs hf)

lemma Linear.shared (h : Linear E) (hne : x ≠ y) : (star (star E x) y).card ≤ 1 := by
  apply card_le_one.mpr
  simp only [mem_star]
  exact fun _ a _ b => h a.1.1 b.1.1 hne a.1.2 a.2 b.1.2 b.2

lemma RankThree.mono {T : Finset V} {F : Edges V} (h : RankThree S E)
    (ht : T ⊆ S) (hf : F ⊆ E) : RankThree T F :=
  fun e he => (card_le_card (inter_subset_inter (Subset.refl e) ht)).trans (h e (hf he))

lemma stay {e : Finset V} (hn : x ∉ e) : e ∩ S.erase x = e ∩ S := by
  ext v
  simp only [mem_inter, mem_erase]
  exact ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, by rintro rfl; exact hn a.1, a.2⟩⟩

lemma shrink {e : Finset V} (hx : x ∈ S) (he : x ∈ e) :
    (e ∩ S.erase x).card + 1 = (e ∩ S).card := by
  have eq : e ∩ S.erase x = (e ∩ S).erase x := by
    ext; simp [and_left_comm]
  rw [eq, card_erase_add_one (mem_inter.mpr ⟨he, hx⟩)]

lemma Large.delete (h : Large S E) (y : V) : Large (S.erase y) (Enforcer.delete E y) := by
  intro e he
  obtain ⟨hem, hn⟩ := mem_delete.mp he
  rw [stay hn]
  exact h e hem

lemma split_weight (S : Finset V) (E : Edges V) (x : V) :
    cost S E x + weight S (delete E x) = weight S E :=
  sum_filter_add_sum_filter_not E (x ∈ ·) (value S)

lemma weight_delete (S : Finset V) (E : Edges V) (x : V) :
    cost S E x + weight (S.erase x) (delete E x) = weight S E := by
  refine Eq.trans ?_ (split_weight S E x)
  refine congrArg (_ + ·) (sum_congr rfl fun e he => ?_)
  simp only [value, stay (mem_delete.mp he).2]

lemma weight_avoid (hr : RankThree S E) (hx : x ∈ S) :
    weight (S.erase x) E = weight S E + cost S E x := by
  rw [← split_weight (S.erase x) E x, ← weight_delete S E x]
  have hd : cost (S.erase x) E x = cost S E x * 2 := by
    unfold cost weight
    rw [Nat.mul_two, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨hem, hxe⟩ := mem_star.mp he
    have h := shrink hx hxe
    have h3 := hr e hem
    unfold value
    rw [show 3 - (e ∩ S.erase x).card = 3 - (e ∩ S).card + 1 by omega, pow_succ, Nat.mul_two]
  omega

lemma Large.bound (h : Large S E) {e : Finset V} (he : e ∈ E) : value S e ≤ 2 := by
  have := h e he
  unfold value
  rcases (show 3 - (e ∩ S).card = 0 ∨ 3 - (e ∩ S).card = 1 by omega) with a | a <;>
    rw [a] <;> decide

lemma star_delete (E : Edges V) (x y : V) : star (delete E y) x = delete (star E x) y := by
  ext; simp [and_right_comm]

lemma degree_delete (E : Edges V) (x y : V) : degree (delete E y) x ≤ degree E x := by
  unfold degree
  rw [star_delete]
  exact card_le_card (filter_subset ..)

lemma cost_drop (hl : Linear E) (hg : Large S E) (hne : x ≠ y) :
    cost S E x ≤ cost (S.erase y) (delete E y) x + 2 := by
  have h : cost S (star E x) y ≤ 2 := by
    calc
      _ ≤ ∑ _e ∈ star (star E x) y, 2 := sum_le_sum fun e he =>
          hg.bound (mem_star.mp (mem_star.mp he).1).1
      _ ≤ 2 := by simp; have := hl.shared hne; omega
  unfold cost
  rw [star_delete]
  have := weight_delete S (star E x) y
  unfold cost at this h
  omega

lemma deficit_delete (S : Finset V) (E : Edges V) (z y : V) :
    deficit (S.erase y) (delete E y) z ≤ deficit S E z := by
  unfold deficit
  rw [star_delete]
  refine le_trans (b := ∑ e ∈ delete (star E z) y, (3 - (e ∩ S).card)) ?_
    (sum_le_sum_of_subset (filter_subset ..))
  exact sum_le_sum fun e he => by rw [stay (mem_delete.mp he).2]

lemma deficit_avoid (hl : Linear E) (hx : x ∈ S) (hne : z ≠ x) :
    deficit (S.erase x) E z ≤ deficit S E z + 1 := by
  unfold deficit
  calc
    _ ≤ ∑ e ∈ star E z, ((3 - (e ∩ S).card) + if x ∈ e then 1 else 0) := by
      refine sum_le_sum fun e _ => ?_
      by_cases he : x ∈ e
      · simp only [he, ↓reduceIte]; have := shrink hx he; omega
      · simp only [he, ↓reduceIte, stay he, Nat.add_zero, le_refl]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter]
      simpa [star] using Nat.add_le_add_left (hl.shared hne)
        (∑ e ∈ star E z, (3 - (e ∩ S).card))

lemma weight_pos {n : ℕ} (h : n < weight S E) : E.Nonempty := by
  by_contra! hn
  simp [hn, weight] at h
