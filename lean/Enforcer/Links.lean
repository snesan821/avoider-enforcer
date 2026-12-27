import Enforcer.Board

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}
  {x y z u v : V} {q : ℕ}

lemma Board.paired (h : Board S E) (hx : x ∈ S) (hy : y ∈ S) (hn : x ≠ y) :
    link S E x y = 2 ↔ ∃ e ∈ E, e ∩ S = {x,y} := by
  have a := h.edge hn
  constructor
  · intro he
    have h1 : (star (star E x) y).card = 1 := show meet E x y = 1 by omega
    obtain ⟨e,eq⟩ := card_eq_one.mp h1
    have hem : e ∈ star (star E x) y := by simp [eq]
    simp only [mem_star] at hem
    unfold link cost weight at he
    rw [eq, sum_singleton, h.val hem.1.1] at he
    refine ⟨e, hem.1.1, (eq_of_subset_of_card_le ?_ ?_).symm⟩
    · exact insert_subset (mem_inter.mpr ⟨hem.1.2,hx⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hem.2,hy⟩))
    · simp [hn]; omega
  · rintro ⟨e,he,eq⟩
    have hem : e ∈ star (star E x) y := by
      have a : x ∈ e ∩ S := by simp [eq]
      have b : y ∈ e ∩ S := by simp [eq]
      exact mem_star.mpr ⟨mem_star.mpr ⟨he,(mem_inter.mp a).1⟩,(mem_inter.mp b).1⟩
    have c : star (star E x) y = {e} := by
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hem)
        (by rw [card_singleton]; exact a.1)).symm
    simp [link,cost,weight,c,value,eq,hn]

lemma Board.hasPair (h : Board S E) (hx : x ∈ S) (hd : 0 < deficit S E x) :
    ∃ y ∈ S, x ≠ y ∧ link S E x y = 2 := by
  have ex : ∃ e ∈ star E x, (e ∩ S).card = 2 := by
    by_contra! hh
    have hz : deficit S E x = 0 := sum_eq_zero fun e he => by
      have := hh e he
      have := h.big e (mem_star.mp he).1
      omega
    omega
  obtain ⟨e,he,eq⟩ := ex
  obtain ⟨hem,hxe⟩ := mem_star.mp he
  have hm := mem_inter.mpr ⟨hxe,hx⟩
  obtain ⟨y,hy⟩ := card_eq_one.mp (show ((e ∩ S).erase x).card = 1 by
    rw [card_erase_of_mem hm,eq])
  have ym : y ∈ (e ∩ S).erase x := by simp [hy]
  obtain ⟨hn,hy'⟩ := mem_erase.mp ym
  have hyS := (mem_inter.mp hy').2
  refine ⟨y,hyS,hn.symm,(h.paired hx hyS hn.symm).mpr ⟨e,hem,?_⟩⟩
  rw [← hy,insert_erase hm]

lemma Board.shrinks (h : Board S E) (hx : x ∈ S) (hz : z ∈ S) (hn : x ≠ z)
    (hp : link S E x z = 2) : Single (S.erase x) E z := by
  obtain ⟨e, he, eq⟩ := (h.paired hx hz hn).mp hp
  have ee : e ∩ S.erase x = (e ∩ S).erase x := by ext; simp [and_left_comm]
  exact ⟨e,he, by rw [ee,eq,erase_insert (by simp [hn])]⟩

lemma Board.still (h : Board S E) (hy : y ∈ S) (hx : x ∈ S.erase y) (hz : z ∈ S.erase y)
    (hn : x ≠ z) (hp : link S E x z = 2) :
    link (S.erase y) (delete E y) x z = 2 := by
  obtain ⟨e,he,eq⟩ := (h.paired (mem_erase.mp hx).2 (mem_erase.mp hz).2 hn).mp hp
  have hne : y ∉ e := by
    intro hye
    have a := mem_inter.mpr ⟨hye,hy⟩
    rw [eq,mem_insert,mem_singleton] at a
    exact a.elim (mem_erase.mp hx).1.symm (mem_erase.mp hz).1.symm
  exact ((h.del y).paired hx hz hn).mpr ⟨e,mem_delete.mpr ⟨he,hne⟩,(stay hne).trans eq⟩


lemma Board.twoPairs (h : Board S E) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a : link S E x y = 2) (b : link S E x z = 2) : 2 ≤ deficit S E x := by
  have b' := h.still hy (mem_erase.mpr ⟨hxy,hx⟩) (mem_erase.mpr ⟨hyz.symm,hz⟩) hxz b
  have := (h.del y).edge hxz
  have := h.edge hxy
  have := h.price x
  have := (h.del y).price x
  have := degree_split E x y
  have := cost_split S E x y
  omega

lemma Board.isolated (h : Board S E) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a : link S E x y = 2) (b : 0 < link S E x z) : 3 ≤ cost S E x := by
  obtain ⟨e,he,eq⟩ := (h.paired hx hy hxy).mp a
  have hxe : x ∈ e := (mem_inter.mp (show x ∈ e ∩ S by simp [eq])).1
  have hze : z ∉ e := fun hze => by
    have hh := mem_inter.mpr ⟨hze,hz⟩
    simp [eq,hxz.symm,hyz.symm] at hh
  have hd : 1 ≤ degree (delete E z) x := card_pos.mpr
    ⟨e,mem_star.mpr ⟨mem_delete.mpr ⟨he,hze⟩,hxe⟩⟩
  have := degree_split E x z
  have := h.edge hxz
  have := h.edge hxy
  have := h.price x
  omega

end Enforcer
