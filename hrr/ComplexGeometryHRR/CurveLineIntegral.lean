module
public import ComplexGeometryHRR.ThreefoldLine
import ComplexGeometryHRR.CurveConvention
public import ComplexGeometryHRR.OrientationSignValues
import ComplexGeometry.Curve.Euler.CurveEulerDegree
public import ComplexGeometry.Curve.Degree.Basic
import ComplexGeometry.Surface.Intersection.Euler.LocalProduct
/-!
# The first Chern number of a line on a curve

On a compact connected Hausdorff complex curve, integrating the rational first Chern class
of a holomorphic line gives its degree. The curve lies in `Type` as required by the integral
and degree constructions. The index type of the line cocycle may lie in any universe.
-/

public section
noncomputable section
open CategoryTheory TauCeti AtiyahSinger ComplexGeometry ComplexGeometry.ANNSComparison
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace IndexInterop
variable {B : Type} {ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
/-- The integral of the first Chern class of a line over a compact connected curve is its degree. -/
theorem evenIntegral_lineChern (L : LineCocycle ℂ B ι) : evenIntegral ℂ B (lineChern ℂ B L) = L.degree := by
  rw [evenIntegral_eq_inCoordinates ℂ B toCoordinates, lineChern,
    evenIntegral_eq_pairing B toCoordinates (r := 0) (by simp)]
  rw [orientationSign_curve]
  norm_num only [Int.cast_neg, Int.cast_one, Int.reduceNeg, mul_neg, mul_one]
  rw [pairing_rational]
  rw [index_chern_euler]
  have hn (z : singularHomology ℤ B 2) : pairing ℤ 2 (-L.eulerClass) z =
      -pairing ℤ 2 L.eulerClass z := by
    unfold pairing
    erw [map_neg, ModuleCat.hom_neg, LinearMap.neg_apply]
    rfl
  rw [hn]
  push_cast
  norm_num only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, neg_neg]
  have ho : complexFundamentalOrientation B (r := 0) (by simp) =
      complexHomologicalOrientation B := by
    rw [complexHomologicalOrientation_def]
    rfl
  rw [ho]
  exact_mod_cast (pairing_fundamental (complexHomologicalOrientation B)
    Complex.finrank_real_complex L.eulerClass).trans L.eulerNumber_eq_degree
end IndexInterop
