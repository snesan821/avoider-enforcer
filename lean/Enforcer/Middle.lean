import Enforcer.Critical

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}
  {x y z u v : V} {q : ℕ}

/-- No critical move has a cheaper losing reply. The other two critical
vertices would have degree at most three. Count their contributions
together with those of the move, reply and mate. -/
lemma Failure.noCheap (f : Failure S E q) (r : Bad S E y x) :
    cost S E y ≤ cost S E x := by
  by_contra! h
  obtain ⟨hc,hp,z,hz,hzy,hzx,he,hxz,hmiss,hd⟩ := f.cheaper r h
  have hm := f.miss r.hy hz hzy.symm ((link_comm ..).trans hmiss)
  have hyc := mem_crit.mpr ⟨r.hy,hc⟩
  have hz' : z ∈ rest S y x := mem_erase.mpr ⟨hzx,mem_erase.mpr ⟨hzy,hz⟩⟩
  have hs := f.sum
  rw [← add_sum_erase _ _ r.hy,← add_sum_erase _ _ r.hx,← add_sum_erase _ _ hz'] at hs
  have sub : (crit S E q).erase y ⊆ (rest S y x).erase z := by
    intro v hv
    obtain ⟨hn,hv⟩ := mem_erase.mp hv
    obtain ⟨hv,eq⟩ := mem_crit.mp hv
    exact mem_erase.mpr ⟨by rintro rfl; omega,mem_erase.mpr ⟨by rintro rfl; omega,
      mem_erase.mpr ⟨hn,hv⟩⟩⟩
  have lb : 2*(2*q-9) ≤ ∑ v ∈ (rest S y x).erase z, extra S E v := by
    calc
      _ = ∑ _ ∈ (crit S E q).erase y, (2*q-9) := by simp [card_erase_of_mem hyc,f.three]
      _ ≤ ∑ v ∈ (crit S E q).erase y, extra S E v := sum_le_sum fun v hv => by
        obtain ⟨hvz,hv'⟩ := mem_erase.mp (sub hv)
        obtain ⟨hvx,hv'⟩ := mem_erase.mp hv'
        obtain ⟨hvy,hvs⟩ := mem_erase.mp hv'
        have := hd v hvs hvy hvx hvz
        have := (mem_crit.mp (mem_erase.mp hv).2).2
        have := f.price v
        unfold extra
        omega
      _ ≤ _ := sum_le_sum_of_subset sub
  have := f.twoPairs r.mem r.hy hz r.ne hzx.symm hzy.symm hp hxz
  have := f.price x
  have := f.price y
  have := f.def_le x
  have := f.def_le y
  have := f.base hz
  have := f.base r.hy
  have := f.six
  have := f.odd
  unfold extra at hs lb
  omega

lemma Failure.noWay (f : Failure S E q) : False := by
  have adj (y : V) (hy : y ∈ crit S E q) :
      ∃ x ∈ crit S E q, x ≠ y ∧ link S E x y = 2 ∧
        ∃ z ∈ crit S E q, z ≠ x ∧ z ≠ y ∧ link S E z y = 0 := by
    obtain ⟨hy,hc⟩ := mem_crit.mp hy
    obtain ⟨x,r⟩ := f.reply y hy
    obtain ⟨he,hp,hw⟩ := f.witness r (f.noCheap r)
    exact ⟨x,mem_crit.mpr ⟨r.mem,he ▸ hc⟩,r.ne,hp,hw⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (crit S E q).card by rw [f.three]; decide)
  obtain ⟨x,hx,hxy,hp,z,hz,hzx,hzy,hm⟩ := adj y hy
  have cover (t : V) (ht : t ∈ crit S E q) (hty : t ≠ y) : t = x ∨ t = z := by
    obtain ⟨u,v,_,_,_,_,_,all⟩ := f.triple hy
    have a := all x hx hxy
    have b := all z hz hzy
    have c := all t ht hty
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp_all only [ne_eq,not_true_eq_false]
    exact c.symm
  obtain ⟨u,hu,huz,hu2,_⟩ := adj z hz
  have hux : u = x := (cover u hu (by
    rintro rfl
    rw [link_comm] at hm
    omega)).resolve_right huz
  subst u
  obtain ⟨_,_,_,_,v,hv,_,hvx,hv0⟩ := adj x hx
  have hvz := (cover v hv (by
    rintro rfl
    rw [link_comm] at hp
    omega)).resolve_left hvx
  subst v
  rw [link_comm] at hu2
  omega

/-- The induction includes equality at a vertex of degree at least four
that meets every other free vertex. -/
def Limit (S : Finset V) (E : Edges V) (q : ℕ) :=
  ∀ z ∈ S, cost S E z < q ∨ (cost S E z = q ∧ 4 ≤ degree E z ∧
    S.card + deficit S E z ≤ 2 * degree E z + 1)

theorem middle {S : Finset V} {E : Edges V} {q : ℕ}
    (b : Board S E) (ho : S.card % 2 = 1) (hq : 6 ≤ q) (hw : weight S E = S.card + q)
    (hm : Limit S E q) : WinsLast S E := by
  by_contra hl
  obtain ⟨e,he⟩ := weight_pos (show 0 < weight S E by omega)
  have hn := (b.big e he).trans (card_le_card inter_subset_right)
  refine Failure.noWay (S := S) (E := E) (q := q)
    ⟨b,ho,hq,hw,fun z hz => by have := hm z hz; omega,?_,fun _ => b.bad ho hn hl,?_⟩
  · intro z hz heq
    obtain ⟨_,hd,hf⟩ := (hm z hz).resolve_left (by omega)
    refine ⟨hd,fun y hy hn => ?_⟩
    by_contra! hh
    have := b.miss hz hy hn (by omega)
    omega
  · intro y x r b' k hk heq
    by_contra! hh
    exact r.loss (middle b' r.odd' hk heq (fun z hz => .inl (hh z hz)))
termination_by S.card
decreasing_by have := r.card; omega

end Enforcer
