import Enforcer.Opening

namespace Enforcer
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V} {E : Edges V}
  {x y z u v : V} {q : ℕ}

/-- Two vertices with the exceptional count have degree four and
one pair each. There is a common neighbour away from this pair. -/
lemma Start.both (b : Start S E q) (hz : z ∈ S) (fz : Far S E q z) (hu : u ∈ S)
    (fu : Far S E q u) (hun : u ≠ z) : WinsLast S E := by
  obtain ⟨he,_,hv⟩ := b.high hz fz.1.ge
  have hn := b.many
  have ho := b.odd
  have hv4 (v) (hm : v ∈ S) (h : v ≠ z) : degree E v = 4 := by
    have := (hv v hm h).2
    have := b.deg v hm
    unfold Far at fz
    omega
  have du := hv4 u hu hun
  have bu := (hv u hu hun).1
  have hu' := mem_erase.mpr ⟨hun,hu⟩
  have hz' := mem_erase.mpr ⟨hun.symm,hz⟩
  have hw := b.price u
  have hw' := b.price z
  unfold Far at fz fu
  have hp := (b.high hu fu.1.ge).1
  have hq : q = 5 := by omega
  have ht := b.twice
  rw [← add_sum_erase _ _ hz, ← add_sum_erase _ _ hu'] at ht
  have none (v) (hm : v ∈ S) (a : v ≠ z) (c : v ≠ u) : cost S E v = 4 := by
    have hvm : v ∈ (S.erase z).erase u := mem_erase.mpr ⟨c,mem_erase.mpr ⟨a,hm⟩⟩
    have ha := ht
    rw [← add_sum_erase _ _ hvm] at ha
    have := hv4 v hm a
    have := b.price v
    omega
  have ex : ∃ y ∈ (S.erase z).erase u, 0 < link S E z y ∧ 0 < link S E u y := by
    by_contra! hh
    have hs := b.fan hz
    have hs' := b.fan hu
    rw [← add_sum_erase _ _ hu'] at hs
    rw [← add_sum_erase _ _ hz',erase_right_comm] at hs'
    have ub : ∑ y ∈ (S.erase z).erase u, (meet E z y + meet E u y) ≤
        1 * ((S.erase z).erase u).card := by
      apply sum_upper
      intro y hy
      obtain ⟨hyu,hy'⟩ := mem_erase.mp hy
      have := b.edge hyu.symm
      have := b.edge (mem_erase.mp hy').1.symm
      by_cases ha : 0 < link S E z y
      · have := hh y hy ha
        omega
      · omega
    rw [sum_add_distrib] at ub
    have := b.edge hun
    have := b.edge hun.symm
    have := card_erase_add_one hu'
    have := card_erase_add_one hz
    omega
  obtain ⟨y,hy,hyz,hyu⟩ := ex
  obtain ⟨hn,hy⟩ := mem_erase.mp hy
  obtain ⟨hn',hy⟩ := mem_erase.mp hy
  apply b.plain hy (none y hy hn' hn)
  intro v hm hf
  by_cases h : v = z
  · subst v; exact hyz
  by_cases h' : v = u
  · subst v; exact hyu
  have := none v hm h h'
  unfold Far at hf
  omega

theorem Start.wins (b : Start S E q) : WinsLast S E := by
  by_cases ex : ∃ z ∈ S, Far S E q z
  · obtain ⟨z,hz,fz⟩ := ex
    by_cases ex' : ∃ u ∈ S, Far S E q u ∧ u ≠ z
    · obtain ⟨u,hu,fu,hn⟩ := ex'
      exact b.both hz fz hu fu hn
    obtain ⟨he,_,hv⟩ := b.high hz fz.1.ge
    by_cases hh : S.card ≤ deficit S E z + 4
    · exact b.heavy hz fz.1.ge hh
    have ha : ∃ y ∈ S.erase z, 0 < link S E z y ∧ deficit S E y = 0 := by
      by_contra! hn
      have hs : (∑ v ∈ S.erase z, meet E z v) ≤ ∑ v ∈ S.erase z, deficit S E v :=
        sum_le_sum fun v hm => by
          have := b.edge (mem_erase.mp hm).1.symm
          by_cases h : 0 < link S E z v
          · have := hn v hm h
            omega
          · omega
      have ht := b.twice
      rw [← add_sum_erase _ _ hz] at ht
      have := b.fan hz
      unfold Far at fz
      omega
    obtain ⟨y,hy,ha,h0⟩ := ha
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    apply b.plain hy
    · have := (hv y hy hn).2
      have := b.deg y hy
      have := b.price y
      unfold Far at fz
      omega
    · intro u hu fu
      have heq : u = z := by by_contra h; exact ex' ⟨u,hu,fu,h⟩
      exact heq.symm ▸ ha
  by_cases h : ∃ y ∈ S, cost S E y = 4
  · obtain ⟨y,hy,hc⟩ := h
    exact b.plain hy hc fun z hz hf => (ex ⟨z,hz,hf⟩).elim
  push Not at h
  exact b.noFour h

end Enforcer
