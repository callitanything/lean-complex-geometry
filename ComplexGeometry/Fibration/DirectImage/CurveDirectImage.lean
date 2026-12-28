module

public import ComplexGeometry.Curve.LinearSeries.Pullback
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# Direct image of lines from the base curve

The isomorphism acts by ordinary pullback on each open.
-/

@[expose] public noncomputable section

open CategoryTheory Function Opposite Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {ι : Type*} (L : LineCocycle ℂ B ι)

variable [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

/-- Linearity over the whole ring of functions on the open. -/
def curvePullbackEquivOn (U : Opens B) :
    L.moduleSheaf.val.obj (op U) ≃ₗ[(holomorphicStructureSheaf ℂ B).obj.obj (op U)]
      ((holomorphicPushforward hp).obj (L.pullback hp).moduleSheaf).val.obj (op U) :=
  LinearEquiv.ofBijective
    (show L.moduleSheaf.val.obj (op U) →ₗ[(holomorphicStructureSheaf ℂ B).obj.obj (op U)]
        ((holomorphicPushforward hp).obj (L.pullback hp).moduleSheaf).val.obj (op U) from
      { toFun := fun s ↦ L.pullbackOn hp U s
        map_add' := by
          intro a b
          exact (L.pullbackOn hp U).map_add a b
        map_smul' := by
          intro r a
          apply Subtype.ext
          rfl
      })
    (by exact L.bijective_pullbackOn_curve e hp ho hs hpr hconn U)

/-- The comparison map in the category of modules over the structure sheaf. -/
def curvePullbackDirectImageIso :
    L.moduleSheaf ≅ (holomorphicPushforward hp).obj (L.pullback hp).moduleSheaf :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun U ↦ (L.curvePullbackEquivOn e hp ho hs hpr hconn (unop U)).toModuleIso) (by
        intro U V i
        ext s
        rfl
      ))

theorem curvePullbackDirectImageIso_hom_app (U : Opens B) (s : L.sectionsOn U) :
    (L.curvePullbackDirectImageIso e hp ho hs hpr hconn).hom.val.app (op U) s =
      L.pullbackOn hp U s := by
  change (((SheafOfModules.forget _).map
    (L.curvePullbackDirectImageIso e hp ho hs hpr hconn).hom).app (op U) s) = _
  simp only [curvePullbackDirectImageIso, Functor.preimageIso_hom, Functor.map_preimage]
  rfl

end ComplexGeometry.LineCocycle
