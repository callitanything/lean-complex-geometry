module

public import ComplexGeometry.Surface.Ruled.Numerical.AcyclicLine
public import ComplexGeometry.Fibration.DirectImage.CurveDirectImage
public import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler

/-!
# Cohomology of pullbacks along holomorphic projective line bundles
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsHolomorphicFiberBundle

open Module LineCocycle CurveDivisor

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

/-- The isomorphism uses pullback on the base and the inverse of the
acyclic direct image comparison. -/
def spherePullbackCohomology (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) {ι : Type*} (D : LineCocycle ℂ B ι) (q : ℕ) :
    D.cohomology q ≃ₗ[ℂ] (D.pullback h.1).cohomology q := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  let u := D.curvePullbackDirectImageIso e h.1 h.isOpenMap h.2.1
    h.1.continuous.isProperMap (fun b _ ↦ h.isPreconnected_fiber b)
  let b := Classical.arbitrary B
  have hz : -1 ≤ ((line (point b)).pullback h.1).intersectionNumber d (D.pullback h.1) := by
    rw [intersectionNumber_comm,intersectionNumber_pullback_of_degree h.1 b,
      (h.sphere_fiber_numbers d b).2.2.1,mul_zero]
    decide
  exact (moduleCohomologyEquiv q u).trans (h.sphereDirectImageEquiv d b _ hz q).symm

def sphereHolomorphicCohomology (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (q : ℕ) :
    holomorphicCohomology ℂ B q ≃ₗ[ℂ] holomorphicCohomology E X q :=
  (moduleCohomologyEquiv q (trivialModuleIso ℂ B)).symm.trans
    ((h.spherePullbackCohomology d (trivial ℂ B) q).trans
      (moduleCohomologyEquiv q (trivialModuleIso E X)))

theorem subsingleton_holomorphic_of_sphere (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (holomorphicCohomology E X q) := by
  have := (trivial ℂ B).subsingleton_cohomology_curve q hq
  exact ((h.sphereHolomorphicCohomology d q).symm.trans
    (moduleCohomologyEquiv q (trivialModuleIso ℂ B)).symm).injective.subsingleton

end ComplexGeometry.IsHolomorphicFiberBundle
