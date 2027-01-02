module

public import ComplexGeometry.LineBundle.Euler.LineEulerClass
import ComplexGeometry.Curve.Euler.CurveSectionIndex
public import ComplexGeometry.Curve.Degree.Basic
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations

/-!
# Effective lines on a compact Riemann surface
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Bundle Module
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

variable {B : Type} {ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]
  (L : LineCocycle ℂ B ι)

/-- The value of `L.eulerClass` on the fundamental class of `complexHomologicalOrientation B`, for a
line on a compact Hausdorff curve. The base and the fibers use the same complex orientation
convention. On a connected curve it is the degree of `L`, by `eulerNumber_eq_degree`. -/
def eulerNumber : ℤ :=
  ((complexHomologicalOrientation B).evalFundamentalClass Complex.finrank_real_complex
    Singular.integerCoefficients.{0} (ContinuousMap.id B) L.eulerClass).down

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

variable [ConnectedSpace B] {s : L.sections}

theorem eulerNumber_eq_degree_zeroDivisor (hs : s ≠ 0) :
    L.eulerNumber = CurveDivisor.degree (L.zeroDivisor s hs) := by
  classical
  let e (z : B) := L.bundleCore.localTriv (L.indexAt z)
  have (z : B) : (e z).IsLinear ℂ := inferInstanceAs
    ((L.bundleCore.localTriv (L.indexAt z)).IsLinear ℂ)
  have ht := eval_complexEulerClass_eq_sum_curveOrderAt
    (V := L.bundleCore.Fiber) (s := L.sectionsEquiv s)
    (L.sectionsEquiv s).contMDiff.continuous (L.finite_zeroSet hs)
    e (fun z _ ↦ L.mem_domain z) (fun z _ ↦ L.mem_sections_iff_at_index.mp s.property z)
  refine ht.trans ?_
  rw [CurveDivisor.degree_eq_sum]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext b
  simp only [Set.Finite.mem_toFinset, L.support_zeroDivisor hs]
  exact (L.finite_zeroSet hs).mem_toFinset

theorem eulerNumber_eq_degree_of_section (hs : s ≠ 0) :
    L.eulerNumber = L.degree :=
  (L.eulerNumber_eq_degree_zeroDivisor hs).trans (degree_zeroDivisor hs)

end ComplexGeometry.LineCocycle
