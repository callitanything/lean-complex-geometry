module

import ComplexGeometry.Curve.Chern.PointLogSingular
public import ComplexGeometry.Topology.Winding.Circle
public import ComplexGeometry.Topology.Cohomology.Evaluation.SubsetEvaluation
public import ComplexGeometry.LineBundle.Chern.Periods
public import ComplexGeometry.Curve.Point.Divisor

/-!
# The exponential class of a point evaluated on a relative boundary

The integer is the winding number of the centered coordinate on the
boundary of the local class. No orientation is built into the boundary
class or into the comparison with global homology.
-/

@[expose] public noncomputable section

open CategoryTheory ANNS ANNS.AlgebraicTopology
open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open scoped Simplicial Classical

namespace ComplexGeometry.CurveDivisor

open scoped Manifold ContDiff
open Singular

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [T2Space B]
  [IsManifold 𝓘(ℂ) ∞ B]

variable (b : B) (D : Set B)

/-- The punctured patch in the chart, as a subspace of the patch itself. -/
abbrev puncturedPatch := (Subtype.val ⁻¹' ({b}ᶜ : Set B) : Set D)

/-- The centered coordinate on the punctured patch. -/
def puncturedParameter (hs : D ⊆ (chartAt ℂ b).source) : C(puncturedPatch b D, ℂ) :=
  ⟨fun x ↦ curveParameter b x.val.val,
    (contMDiffOn_curveParameter b).continuousOn.comp_continuous
      (continuous_subtypeVal.comp continuous_subtypeVal) (fun x ↦ hs x.val.property)⟩

omit [T2Space B] in
theorem puncturedParameter_ne_zero (hs : D ⊆ (chartAt ℂ b).source)
    (x : puncturedPatch b D) : puncturedParameter b D hs x ≠ 0 := by
  exact (curveParameter_eq_zero_iff (hs x.val.property)).not.mpr x.property

variable [ParacompactSpace B]

variable {D}

theorem chernPeriods_point_eq_winding (hD : IsOpen D) (hb : b ∈ D)
    (hs : D ⊆ (chartAt ℂ b).source) (u : IntegralHomology B 2)
    (t : ((subsetPair (puncturedPatch b D)).chainComplex integerCoefficients.{0}).homology 2)
    (h : (subsetPair ({b}ᶜ : Set B)).homologyπ integerCoefficients.{0} 2 u =
      SSetPair.homologyMap (subsetPairMap D {b}ᶜ) integerCoefficients.{0} 2 t) :
    (line (point b)).chernPeriods u =
      Winding.periods (puncturedParameter b D hs) (puncturedParameter_ne_zero b D hs)
        ((subsetPair (puncturedPatch b D)).homologyδ integerCoefficients.{0} 2 1 rfl t) := by
  obtain ⟨z, hz, hzD, hzV⟩ := exists_point_cocycle b hD hb hs
  change evalSingular B ℤ 2 (line (point b)).firstChern u = _
  rw [hz]
  change evalSingular B ℤ 2 (ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge.ordinaryClass (TopCat.of B) ℤ 2 z) u =
    simplicialEval (Winding.cocycle (puncturedParameter b D hs) (puncturedParameter_ne_zero b D hs)) _
  apply evalSingular_of_local_coboundary D ({b}ᶜ : Set B) z
    (by intro s h; exact hzV s h) (Winding.cochain (curveParameter b)) hzD
    (Winding.cocycle (puncturedParameter b D hs) (puncturedParameter_ne_zero b D hs))
  · intro s
    rfl
  · exact h

theorem chernPeriods_point_eq_circle (hD : IsOpen D) (hb : b ∈ D)
    (hs : D ⊆ (chartAt ℂ b).source) (u : IntegralHomology B 2)
    (t : ((subsetPair (puncturedPatch b D)).chainComplex integerCoefficients.{0}).homology 2)
    (h : (subsetPair ({b}ᶜ : Set B)).homologyπ integerCoefficients.{0} 2 u =
      SSetPair.homologyMap (subsetPairMap D {b}ᶜ) integerCoefficients.{0} 2 t) :
    (line (point b)).chernPeriods u =
      Winding.circlePeriods (FirstHomology.map
        (Winding.radial (puncturedParameter b D hs) (puncturedParameter_ne_zero b D hs))
        ((subsetPair (puncturedPatch b D)).homologyδ integerCoefficients.{0} 2 1 rfl t)) := by
  rw [chernPeriods_point_eq_winding b hD hb hs u t h]
  symm
  apply Winding.circlePeriods_map
  intro x
  rfl

end ComplexGeometry.CurveDivisor
