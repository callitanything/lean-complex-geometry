module

import ComplexGeometry.Curve.Period.AreaVanish
import ComplexGeometry.Topology.Cohomology.Cech.AreaDifferences
import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic
public import ComplexGeometry.Topology.Homology.Singular.SingularSimplices
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
import ComplexGeometry.Topology.Cohomology.Cech.AreaPrimitive
import ComplexGeometry.Topology.Cohomology.Cech.CupCech

/-!
# Definiteness on the kernel of the comparison with the structure sheaf
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII
open ANNS.Integral.SimplicialCochains Singular
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial ComplexConjugate

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

set_option backward.isDefEq.respectTransparency false in
/-- A complex class in the kernel vanishes if the imaginary part of its
product with its conjugate is a real coboundary. -/
theorem ordinaryClass_zero_of_area
    (a : SC (G := ℂ) (singularSet B) 1) (w : Cochain (singularSet B) ℝ 1)
    (hw : ∀ s, differential (singularSet B) ℝ 1 w s =
      (a.val ((singularSet B).δ 0 s) * conj (a.val ((singularSet B).δ 2 s))).im)
    (hh : singularToHolomorphic ℂ B (AddMonoidHom.id ℂ) 1
      (ordinaryClass (TopCat.of B) ℂ 1 a) = 0) :
    ordinaryClass (TopCat.of B) ℂ 1 a = 0 := by
  let := ChartedSpace.locallyPathConnectedSpace ℂ B
  obtain ⟨U,hU,hcU⟩ := exists_contractible_coordinate_cover ℂ B
  choose f l hf hl using fun i ↦ @exists_area_primitives B _ a w hw (U i) (hcU i)
  let z := edgeCech (X := TopCat.of B) (U := U) (a := a) hf
  have hz := edgeCech_closed (X := TopCat.of B) (U := U) (a := a) hf
  have he := toSingular_edgeCech (X := TopCat.of B) (U := U) (a := a) hf hU
  have hm := singularToHolomorphic_cover ℂ B (AddMonoidHom.id ℂ) hU (cl z hz)
  rw [show toSingular hU ℂ 1 (cl z hz) = _ from he,map_neg,hh,neg_zero] at hm
  let c (i j x : B) := l i x - l j x - (f j x * conj (f j x - f i x)).im
  have hκ := period_eq_zero_of_area hU z hz hm.symm c
    (fun _ i j hi hj ↦ isLocallyConstant_area_difference hi hj (hf i) (hf j) (hl i) (hl j))
    (by
      intro i j k x hi hj hk
      unfold z
      have h := edgeCech_value (X := TopCat.of B) (U := U) (a := a) (f := f) hf
      rw [h j k x hj hk,h i j x hi hj]
      exact area_difference_add (fun i ↦ f i x) (fun i ↦ l i x) i j k)
  apply neg_eq_zero.mp
  rw [← he,← sheaf_kappa (locallyContractible_of_real_model ℂ B) hU,hκ,map_zero]

end ComplexGeometry
