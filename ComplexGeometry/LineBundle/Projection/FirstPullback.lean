module

public import ComplexGeometry.Fibration.DirectImage.CurvePullbackUnit
import ComplexGeometry.Sheaf.DirectImage.Curve.CurveFirstImage
import ComplexGeometry.LineBundle.Projection.PullbackProjection
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdgeKernel

/-!
# The two summands of the first cohomology dimension for a pullback
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace B] [Nontrivial B] [PreconnectedSpace X]
  (hpr : IsProperMap p) (hs : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))
  {ι κ : Type*} (L : LineCocycle ℂ B ι)
  {R : LineCocycle ℂ B κ} (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

open Module

def LineCocycle.firstPullbackEdgeKer :
    L.cohomology 1 ≃ₗ[ℂ] LinearMap.ker (moduleFirstEdge hp (L.pullback hp).moduleSheaf) :=
  letI := L.isIso_pullbackUnit_of_curve hp hpr hs hc
  (moduleCohomologyEquiv 1 (asIso (L.pullbackUnit hp))).trans (moduleBaseEdgeEquiv hp)

include hpr hs hc φ in
/-- The two contributions to the first cohomology of any pullback. -/
theorem LineCocycle.finrank_first_pullback :
    finrank ℂ ((L.pullback hp).cohomology 1) =
      finrank ℂ (L.cohomology 1) + finrank ℂ (R.tensor L).sections := by
  let := L.isIso_pullbackUnit_of_curve hp hpr hs hc
  exact ((L.pullback hp).isCoherent.finrank_first_curve hp hpr).trans (congrArg₂ (· + ·)
    (moduleCohomologyEquiv 1 (asIso (L.pullbackUnit hp))).finrank_eq.symm
    ((L.pullbackImageCohomologyEquiv hp 1 φ 0).trans (R.tensor L).cohomologyZero).finrank_eq)

end ComplexGeometry
