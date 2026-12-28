module

public import ComplexGeometry.Fibration.DirectImage.Map
public import ComplexGeometry.Fibration.DirectImage.CurveDirectImage

/-!
# An isomorphism from a multiplier bijective on tubes
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {A : LineCocycle ℂ B ι} {K : LineCocycle E M κ}
  (a : (A.pullback hp).Hom K)
  (ha : ∀ U : Opens B, Bijective (a.mapOn (fibreTube hp.continuous U)))

def directIsoOfTubes : A.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf :=
  A.curvePullbackDirectImageIso e hp ho hs hpr hconn ≪≫ a.pushforwardIso hp ha

theorem directIsoOfTubes_hom :
    (directIsoOfTubes e hp ho hs hpr hconn a ha).hom = directMap hp a := by
  ext U s
  cases U with
  | op U =>
    change A.sectionsOn U at s
    change (a.pushforwardIso hp ha).hom.val.app (op U)
      ((A.curvePullbackDirectImageIso e hp ho hs hpr hconn).hom.val.app (op U) s) =
    (directMap hp a).val.app (op U) s
    rw [curvePullbackDirectImageIso_hom_app]
    exact (Hom.pushforwardIso_hom_app hp a ha U (A.pullbackOn hp U s)).trans
      (directMap_app hp a U s).symm

include e ho hs hpr hconn ha in
theorem isIso_directMap_of_tubes : IsIso (directMap hp a) := by
  rw [← directIsoOfTubes_hom e hp ho hs hpr hconn a ha]
  infer_instance

end ComplexGeometry.LineCocycle
