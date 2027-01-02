module

public import ComplexGeometry.Sheaf.HolomorphicDeRham.Cotangent
public import ComplexGeometry.Sheaf.Cohomology.Scalar.OfModule
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Manifold.Germ.ScalarGerm
import ComplexGeometry.Manifold.OneForm.Holomorphic.Differential

/-!
# The holomorphic differential on functions as a map of additive sheaves
-/

public noncomputable section

open Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open CategoryTheory Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U V : Opens X} {x : X}

open holomorphicGerms

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem gradient_congr {f g : X → ℂ} (he : f =ᶠ[𝓝 x] g) :
    mvfderiv 𝓘(ℂ,E) f x = mvfderiv 𝓘(ℂ,E) g x :=
  he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))

/-- The differential of a holomorphic function, as a holomorphic covector section on its domain. -/
@[expose] def gradient (f : HolomorphicFunction E U) : sections E U :=
  ⟨fun y ↦ mvfderiv 𝓘(ℂ,E) (extend f) y.val,by
    intro x hx
    have h : RegularAt (mvfderiv 𝓘(ℂ,E) (extend f)) x :=
      holomorphicOneForms.contMDiffAt_chartCovector_mvfderiv (contMDiffAt_extend f hx)
    apply h.congr
    filter_upwards [U.isOpen.eventually_mem hx] with y hy
    rw [representative_apply _ hy]⟩

theorem gradient_add (f g : HolomorphicFunction E U) :
    gradient (f + g) = gradient f + gradient g := by
  apply Subtype.ext
  funext y
  refine (gradient_congr (E := E)
    (show extend (f + g) =ᶠ[𝓝 y.val] extend f + extend g from ?_)).trans
    (mvfderiv_add ((contMDiffAt_extend f y.property).mdifferentiableAt (by simp))
      ((contMDiffAt_extend g y.property).mdifferentiableAt (by simp)))
  filter_upwards [U.isOpen.eventually_mem y.property] with z hz
  rw [Pi.add_apply,extend_apply _ hz,extend_apply _ hz,extend_apply _ hz]
  rfl

theorem gradient_smul (c : ℂ) (f : HolomorphicFunction E U) :
    gradient (c • f) = c • gradient f := by
  apply Subtype.ext
  funext y
  refine (gradient_congr (E := E)
    (show extend (c • f) =ᶠ[𝓝 y.val] c • extend f from ?_)).trans (mvfderiv_const_smul c)
  filter_upwards [U.isOpen.eventually_mem y.property] with z hz
  rw [Pi.smul_apply,extend_apply _ hz,extend_apply _ hz]
  rfl

variable (E X)

/-- First differential of the holomorphic de Rham sequence. -/
@[expose] def d₀ : holomorphicAdditiveSheaf E X ⟶ additiveSheaf (cotangent E X) where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom {
      toFun := fun f ↦ gradient (U := unop U) (E := E) f
      map_add' := gradient_add
      map_zero' := by
        have he := gradient_add (0 : HolomorphicFunction E (unop U : Opens X)) 0
        rw [zero_add] at he
        exact (add_left_cancel (he.symm.trans (add_zero _).symm))
    }
    naturality := by
      intro U V i
      ext f
      change gradient (E := E) (U := unop V) _ = restrict i.unop.le (gradient _)
      apply Subtype.ext
      funext y
      apply gradient_congr
      filter_upwards [(unop V).isOpen.eventually_mem y.property] with z hz
      rw [extend_apply _ hz,extend_apply _ (i.unop.le hz)]
      rfl
  }

theorem compatible_d₀ : SheafScalars.Compatible
    (SheafScalars.ofModule (.unit (holomorphicStructureSheaf E X)))
    (SheafScalars.ofModule (cotangent E X)) (d₀ E X) := by
  intro c
  ext V f
  exact gradient_smul c (f : HolomorphicFunction E (unop V : Opens X))

end ComplexGeometry.HolomorphicDeRham
