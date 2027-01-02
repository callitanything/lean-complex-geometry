module

public import ComplexGeometry.Surface.Inoue.Group.LevelCharacters
import ComplexGeometry.Surface.Inoue.Map.Orientation
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealAffineChange
public import ComplexGeometry.Surface.Inoue.Upper.Abelianization
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealAffineCharacter

/-!
# Real affine actions expanding in the given direction

A representation which expands on a positive step and contains
a nonzero translation agrees with the first projection up to an
invertible real affine change, possibly with negative slope.
-/

public section

open Function

namespace ComplexGeometry

namespace UpperExtension

variable (d : UpperExtension)

theorem hom_ext {G : Type*} [Group G] {f g : d.group →* G}
    (hs : f d.stepLift = g d.stepLift)
    (hl : ∀ x, f (d.inclusion x) = g (d.inclusion x)) : f = g := by
  ext x
  obtain ⟨l,hl',n,hx⟩ := d.normal_form x.val x.property
  have he : x = d.inclusion ⟨l,hl'⟩ * d.stepLift ^ n := Subtype.ext hx
  rw [he, map_mul, map_mul, map_zpow, map_zpow, hs, hl]

variable {d} {ρ : d.group →* RealUpperAffine}

theorem displacement_conj (ha : ∀ x, (ρ (d.inclusion x)).a = 1) (x y : d.level)
    (he : d.step * x.val = y.val * d.step) :
    (ρ (d.inclusion y)).b = (ρ d.stepLift).a * (ρ (d.inclusion x)).b := by
  have hm := congrArg (fun g ↦ (ρ g).b)
    (show d.stepLift * d.inclusion x = d.inclusion y * d.stepLift from Subtype.ext he)
  simp only [map_mul, RealUpperAffine.mul_b, ha, one_mul] at hm
  exact add_left_cancel ((add_comm _ _).trans hm).symm

theorem HasUniqueExpandingLine.step_slope (h : d.HasUniqueExpandingLine)
    (ha : ∀ g : d.group, (ρ g).a = 1 ↔ g.val.a = 1)
    (he : 1 < (ρ d.stepLift).a) (ht : RealUpperAffine.HasTranslation ρ) :
    (ρ d.stepLift).a = d.step.a ∧
      ∃ u : ℝ, u ≠ 0 ∧ ∀ x : d.level, (ρ (d.inclusion x)).b = u * x.val.b := by
  have hl (x : d.level) : (ρ (d.inclusion x)).a = 1 :=
    (ha _).mpr (d.diagonal_eq x.property).1
  let χ := RealUpperAffine.displacement (ρ.comp d.inclusion) hl
  obtain ⟨u,hu⟩ := h χ _ he (displacement_conj hl)
  change ∀ x : d.level, (ρ (d.inclusion x)).b = u * x.val.b at hu
  obtain ⟨g,hg,hb⟩ := ht
  let x : d.level := ⟨g.val,(d.mem_level_iff g).mpr ((ha g).mp hg)⟩
  have hn : u * x.val.b ≠ 0 := by rw [← hu]; exact hb
  refine ⟨?_, u, left_ne_zero_of_mul hn, hu⟩
  let y : d.level := ⟨d.step * x.val * d.step⁻¹,
    (Subgroup.mem_normalizer_iff.mp d.normalizes _).mp x.property⟩
  have hy : d.step * x.val = y.val * d.step := (inv_mul_cancel_right _ _).symm
  have hm := displacement_conj hl x y hy
  rw [hu, hu] at hm
  have ht : y.val.b = d.step.a * x.val.b := by
    have hr := congrArg UpperAffine.b hy
    simpa [d.centered] using hr.symm
  apply mul_right_cancel₀ hn
  rw [← hm, ht]
  ring

theorem HasUniqueExpandingLine.rebase (h : d.HasUniqueExpandingLine)
    (ha : ∀ g : d.group, (ρ g).a = 1 ↔ g.val.a = 1)
    (he : 1 < (ρ d.stepLift).a) (ht : RealUpperAffine.HasTranslation ρ) :
    ∃ u v : ℝ, u ≠ 0 ∧
      ρ = (RealUpperAffine.rebase u v).comp (UpperAffine.projection d.group) := by
  obtain ⟨hs,u,hn,hu⟩ := h.step_slope ha he ht
  let v := (ρ d.stepLift).b / (1 - d.step.a)
  refine ⟨u,v,hn,d.hom_ext ?_ (fun x ↦ ?_)⟩
  · apply RealUpperAffine.ext hs
    change (ρ d.stepLift).b = u * d.step.b + (1 - d.step.a) * v
    rw [d.centered, mul_zero, zero_add, mul_div_cancel₀ _ (sub_ne_zero.mpr d.expands.ne)]
  · have hl := (d.diagonal_eq x.property).1
    apply RealUpperAffine.ext (((ha _).mpr hl).trans hl.symm)
    change (ρ (d.inclusion x)).b = u * x.val.b + (1 - x.val.a) * v
    rw [hu, hl, sub_self, zero_mul, add_zero]

end UpperExtension

theorem IsInoueGroup.rebase_of_common_expansion {H : Subgroup UpperAffine}
    (h : IsInoueGroup H) {ρ : H →* RealUpperAffine}
    (he : ∃ g : H, 1 < g.val.a ∧ 1 < (ρ g).a) (ht : RealUpperAffine.HasTranslation ρ) :
    ∃ u v : ℝ, u ≠ 0 ∧ ρ = (RealUpperAffine.rebase u v).comp (UpperAffine.projection H) := by
  obtain ⟨d,rfl,hd⟩ := h.exists_extension_uniqueExpandingLine
  obtain ⟨ha,hb⟩ := h.common_expansion he
  exact hd.rebase ha ((hb _).mpr d.expands) ht

end ComplexGeometry
