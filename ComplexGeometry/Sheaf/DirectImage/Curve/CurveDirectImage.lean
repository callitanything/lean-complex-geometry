module

public import ComplexGeometry.Fibration.Curve.CurveDescent
public import ComplexGeometry.Sheaf.Function.Structure

/-!
# Direct image of the holomorphic structure sheaf over a curve

The map from the unit to the direct image of the unit is composition
with the projection, including on opens containing critical values.
-/

@[expose] public noncomputable section

open CategoryTheory Function Opposite Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

variable [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

/-- On the specified open the module structure upstairs is by pullback. -/
def curveFunctionsEquiv (U : Opens B) :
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
    (by exact bijective_holomorphicPullback_tube e hp ho hs hpr hconn U)

/-- Direct image of holomorphic functions for the stated proper open map. -/
def curveDirectImageIso :
    SheafOfModules.unit (holomorphicStructureSheaf ℂ B) ≅ holomorphicDirectImage hp :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun U ↦ (curveFunctionsEquiv e hp ho hs hpr hconn (unop U)).toModuleIso) (by
        intro U V i
        ext
        rfl
      ))

theorem curveDirectImageIso_hom_app (U : Opens B) (g : HolomorphicFunction ℂ U)
    (x : fibreTube hp.continuous U) :
    (show HolomorphicFunction E (fibreTube hp.continuous U) from
      (curveDirectImageIso e hp ho hs hpr hconn).hom.val.app (op U) g) x =
        g (tubeProjection hp.continuous U x) := by
  change (show HolomorphicFunction E (fibreTube hp.continuous U) from
    (((SheafOfModules.forget _).map (curveDirectImageIso e hp ho hs hpr hconn).hom).app (op U) g)) x = _
  simp only [curveDirectImageIso, Functor.preimageIso_hom, Functor.map_preimage]
  rfl

end ComplexGeometry
