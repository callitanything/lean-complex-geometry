module

public import ComplexGeometry.Topology.Cohomology.Rational.ComplexCombination
import ComplexGeometry.Sheaf.Comparison.Real.RealIndependence
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientScalar

/-!
# Images of weighted periods with arbitrary additive coefficients
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial ComplexConjugate
open Singular

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {I : Type} [Fintype I]
  (a : I → SC (G := ℚ) (singularSet B) 1) (x : I → RationalCohomology B 1) (z : I → ℂ)
  (ha : ∀ i, ordinaryClass (TopCat.of B) ℚ 1 (a i) = rationalCohomologyEquiv B 1 (x i))

include ha

omit [IsManifold 𝓘(ℂ) ∞ B] [ConnectedSpace B] in
theorem holomorphic_complexCombination (L : ℂ →ₗ[ℚ] ℂ) :
    singularToHolomorphic ℂ B L.toAddMonoidHom 1
      (ordinaryClass (TopCat.of B) ℂ 1 (complexCombination a z)) =
    ∑ i, L (z i) • rationalToHolomorphic ℂ B 1 (x i) := by
  rw [ordinaryClass_complexCombination,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let q : ℚ →+ ℂ := (Rat.castHom ℂ).toAddMonoidHom
  have he : L.toAddMonoidHom.comp (complexWeight (z i)).toAddMonoidHom = L (z i) • q := by
    ext t
    change L (t • z i) = L (z i) * (t : ℂ)
    rw [map_smul,Rat.smul_def,mul_comm]
  rw [ha,singularToHolomorphic_coeff,he,singularToHolomorphic_smul]
  rfl

theorem zero_of_complexCombination (hx : LinearIndependent ℚ x)
    (h : ordinaryClass (TopCat.of B) ℂ 1 (complexCombination a z) = 0) : z = 0 := by
  have hr (l : ℂ →ₗ[ℚ] ℝ) (i : I) : l (z i) = 0 := by
    apply realIndependent_rationalToHolomorphic ℂ hx (fun j ↦ l (z j)) _ i
    let L := (Complex.ofRealCLM.toLinearMap.restrictScalars ℚ).comp l
    have he := holomorphic_complexCombination a x z ha L
    rw [h,map_zero] at he
    exact he.symm
  funext i
  exact Complex.ext (hr (Complex.reCLM.toLinearMap.restrictScalars ℚ) i)
    (hr (Complex.imCLM.toLinearMap.restrictScalars ℚ) i)

end ComplexGeometry
