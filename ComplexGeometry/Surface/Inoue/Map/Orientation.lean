module

import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealAffineCharacter
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealUpperAffine
public import ComplexGeometry.Surface.Inoue.Basic

/-!
# The two orientations of the cyclic quotient

The first coordinate of an Inoue group defines a ray in the
one-dimensional space of real characters. A real affine representation
with a nontrivial dilation either preserves or reverses this ray.
-/

public section

open Function Module

namespace ComplexGeometry

namespace IsInoueGroup

variable {H : Subgroup UpperAffine} (h : IsInoueGroup H)
include h

theorem logSlope_proportional (ρ : H →* RealUpperAffine) :
    ∃ c : ℝ, ∀ g : H, Real.log (ρ g).a = c * Real.log g.val.a := by
  obtain ⟨d,rfl,hr⟩ := h.exists_extension
  let p : (⊤ : Subgroup d.group) →* d.group := Subgroup.subtype _
  let α := RealUpperAffine.logSlope ((UpperAffine.projection d.group).comp p)
  let β := RealUpperAffine.logSlope (ρ.comp p)
  obtain ⟨v,hv⟩ := rank_le_one_iff.mp (Cardinal.toENat_le_one.mp (hr ⊤ inferInstance).le)
  obtain ⟨a,ha⟩ := hv α
  obtain ⟨b,hb⟩ := hv β
  have ha' (g : d.group) : a * v (.ofMul ⟨g,Subgroup.mem_top g⟩) = Real.log g.val.a :=
    DFunLike.congr_fun ha (.ofMul ⟨g,Subgroup.mem_top g⟩)
  have hb' (g : d.group) : b * v (.ofMul ⟨g,Subgroup.mem_top g⟩) = Real.log (ρ g).a :=
    DFunLike.congr_fun hb (.ofMul ⟨g,Subgroup.mem_top g⟩)
  have hn : a ≠ 0 := by
    intro he
    have ht := ha' ⟨d.step,d.step_mem⟩
    rw [he, zero_mul] at ht
    exact (Real.log_pos d.expands).ne ht
  refine ⟨b / a, fun g ↦ ?_⟩
  rw [← ha', ← hb', ← mul_assoc, div_mul_cancel₀ _ hn]

theorem common_expansion {ρ : H →* RealUpperAffine}
    (he : ∃ g : H, 1 < g.val.a ∧ 1 < (ρ g).a) :
    (∀ g : H, (ρ g).a = 1 ↔ g.val.a = 1) ∧
    ∀ g : H, 1 < (ρ g).a ↔ 1 < g.val.a := by
  obtain ⟨g,hg,hr⟩ := he
  obtain ⟨c,hc⟩ := h.logSlope_proportional ρ
  have hp : 0 < c := pos_of_mul_pos_left ((hc g) ▸ Real.log_pos hr : 0 < c * Real.log g.val.a)
    (Real.log_pos hg).le
  constructor
  · intro x
    constructor
    · intro hx
      apply Real.eq_one_of_pos_of_log_eq_zero x.val.pos
      have e := hc x
      rw [hx,Real.log_one] at e
      exact (mul_eq_zero.mp e.symm).resolve_left hp.ne'
    · intro hx
      apply Real.eq_one_of_pos_of_log_eq_zero (ρ x).pos
      rw [hc,hx,Real.log_one,mul_zero]
  · intro x
    rw [← Real.log_pos_iff (ρ x).pos.le, ← Real.log_pos_iff x.val.pos.le, hc,
      mul_pos_iff_of_pos_left hp]

end IsInoueGroup

end ComplexGeometry
