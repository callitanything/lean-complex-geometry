module

import ComplexGeometry.Fibration.Curve.CurveDescent
public import ComplexGeometry.Sheaf.Function.Structure
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Direct image of the holomorphic structure sheaf over a curve

The map from the unit to the direct image of the unit is composition
with the projection, including on opens containing critical values.
-/

public noncomputable section

open CategoryTheory Function Opposite Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}

variable (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

variable (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

/-- For a proper open holomorphic surjection to a curve with preconnected regular fibers, pullback
is an equivalence on each open, linear over its holomorphic functions. The source and base are in
`Type` as required by the module-sheaf construction. -/
@[expose] def curveFunctionsEquiv (U : Opens B) :
    (SheafOfModules.unit (holomorphicStructureSheaf ℂ B)).val.obj (op U) ≃ₗ[
      (holomorphicStructureSheaf ℂ B).obj.obj (op U)]
      (holomorphicDirectImage hp).val.obj (op U) :=
  LinearEquiv.ofBijective
    (show
      (SheafOfModules.unit (holomorphicStructureSheaf ℂ B)).val.obj (op U) →ₗ[
        (holomorphicStructureSheaf ℂ B).obj.obj (op U)]
        (holomorphicDirectImage hp).val.obj (op U) from
    { toFun := fun g ↦ holomorphicPullback (contMDiff_tubeProjection hp U) g
      map_add' := by
        intro g h
        rfl
      map_smul' := by
        intro r g
        rfl
    })
    (by exact bijective_holomorphicPullback_tube hp ho hs hpr hconn U)

/-- For a proper open holomorphic surjection to a curve with preconnected regular fibers, the
equivalence acts by composition with the tube projection. -/
theorem curveFunctionsEquiv_apply (U : Opens B) (g : HolomorphicFunction ℂ U) :
    curveFunctionsEquiv hp ho hs hpr hconn U g =
      holomorphicPullback (contMDiff_tubeProjection hp U) g := rfl

/-- For a proper open holomorphic surjection to a curve with preconnected regular fibers, the
structure sheaf is its direct image. Source and base are in `Type` as for module sheaves. -/
@[expose] def curveDirectImageIso :
    SheafOfModules.unit (holomorphicStructureSheaf ℂ B) ≅ holomorphicDirectImage hp :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun U ↦ (curveFunctionsEquiv hp ho hs hpr hconn (unop U)).toModuleIso) (by
        intro U V i
        ext
        rfl
      ))

/-- For a proper open holomorphic surjection to a curve with preconnected regular fibers, the
direct-image comparison acts by composition with the tube projection on every open. -/
theorem curveDirectImageIso_hom_app (U : Opens B) (g : HolomorphicFunction ℂ U) :
    (curveDirectImageIso hp ho hs hpr hconn).hom.val.app (op U) g =
      holomorphicPullback (contMDiff_tubeProjection hp U) g := by
  change (show HolomorphicFunction E (fiberTube hp.continuous U) from
    (curveDirectImageIso hp ho hs hpr hconn).hom.val.app (op U) g) = _
  ext x
  change (show HolomorphicFunction E (fiberTube hp.continuous U) from
    (((SheafOfModules.forget _).map (curveDirectImageIso hp ho hs hpr hconn).hom).app (op U) g)) x = _
  simp only [curveDirectImageIso, Functor.preimageIso_hom, Functor.map_preimage]
  rfl

end ComplexGeometry
