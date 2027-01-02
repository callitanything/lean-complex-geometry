module

public import ComplexGeometry.Surface.Blowup.DirectImage.Acyclic
public import ComplexGeometry.Surface.Blowup.DirectImage.Pullback
public import ComplexGeometry.LineBundle.Cohomology.AcyclicPullback

/-!
# Line bundle cohomology is preserved by a point blow-up
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]

open CategoryTheory Limits

variable {ι : Type*} (L : LineCocycle E X ι)

/-- The comparison uses the unit on sections and the acyclic direct image. -/
def cohomologyEquiv (q : ℕ) :
    L.cohomology q ≃ₗ[ℂ] (L.pullback (contMDiff_blowdown e a)).cohomology q := by
  let := isIso_pullbackUnit e a L
  exact L.acyclicPullbackEquiv _ (isZero_higherDirectImage e a L) q

theorem cohomologyEquiv_zero (x : L.cohomology 0) :
    (L.pullback (contMDiff_blowdown e a)).cohomologyZero (cohomologyEquiv e a L 0 x) =
      L.pullbackSections (contMDiff_blowdown e a) (L.cohomologyZero x) := by
  let := isIso_pullbackUnit e a L
  exact L.acyclicPullbackEquiv_zero _ (isZero_higherDirectImage e a L) x

theorem holomorphicEulerChar_pullback :
    (L.pullback (contMDiff_blowdown e a)).holomorphicEulerChar = L.holomorphicEulerChar := by
  let := isIso_pullbackUnit e a L
  exact L.holomorphicEulerChar_pullback_of_acyclic _ (isZero_higherDirectImage e a L)

theorem structureEulerChar_eq :
    structureEulerChar E (PointBlowup e a) = structureEulerChar E X :=
  holomorphicEulerChar_pullback e a (LineCocycle.trivial E X)

end PointBlowup

end ComplexGeometry
