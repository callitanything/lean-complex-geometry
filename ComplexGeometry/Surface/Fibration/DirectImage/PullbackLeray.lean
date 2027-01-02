module

public import ComplexGeometry.LineBundle.Projection.PullbackProjection
public import ComplexGeometry.Surface.Fibration.DirectImage.PullbackSecondVanishing
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue

/-!
# Leray comparison for twists of the first image line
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
  [PreconnectedSpace X] [CompactSpace B]

open Module

variable {κ ι : Type*} (L : LineCocycle ℂ B ι) {R : LineCocycle ℂ B κ}
  (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

/-- The second cohomology of a twist from the base is the first
cohomology of the corresponding twist of the first image line. -/
def LineCocycle.secondPullbackEquiv (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
    (d : finrank ℂ E = 2) :
    (L.pullback hp).cohomology 2 ≃ₗ[ℂ] (R.tensor L).cohomology 1 :=
  (L.secondImageEquiv_pullback hp hpr hc d).trans (L.pullbackImageCohomologyEquiv hp 1 φ 1)

end ComplexGeometry
