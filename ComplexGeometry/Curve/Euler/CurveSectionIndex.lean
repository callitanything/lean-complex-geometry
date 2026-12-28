module

public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Holomorphic
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import ComplexGeometry.Curve.Germ.CurveOrder

/-!
# Evaluation of the Euler class by a section on a curve
-/

public section

open CategoryTheory TauCeti Bundle Module Filter
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B]
  {V : B → Type} [TopologicalSpace (TotalSpace ℂ V)] [∀ b, AddCommGroup (V b)]
  [∀ b, Module ℝ (V b)] [∀ b, Module ℂ (V b)] [∀ b, IsScalarTower ℝ ℂ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]

/-- Only the germs at the zeros of the section need to be holomorphic.
Both orientations are the canonical complex ones. -/
theorem eval_complexEulerClass_eq_sum_curveOrderAt {s : ∀ b, V b}
    (hs : Continuous fun b ↦ TotalSpace.mk' ℂ b (s b)) (hZ : {b | s b = 0}.Finite)
    (e : B → Trivialization ℂ (π ℂ V)) [∀ z, (e z).IsLinear ℂ]
    (he : ∀ z, s z = 0 → z ∈ (e z).baseSet)
    (ha : ∀ z, s z = 0 → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞
      (fun b ↦ (e z (TotalSpace.mk' ℂ b (s b))).2) z) :
    ((complexHomologicalOrientation B).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id B)
      (complexEulerClass ℂ V (r := 0) (finrank_self ℂ))).down =
      ∑ z ∈ hZ.toFinset,
        ((curveOrderAt (fun b ↦ (e z (TotalSpace.mk' ℂ b (s b))).2) z).toNat : ℤ) := by
  let := VectorBundle.restrictScalars ℝ ℂ ℂ V
  let (z : B) : (e z).IsLinear ℝ := Trivialization.isLinear_restrictScalars ℝ ℂ (e z)
  rw [complexEulerClass_def]
  refine VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_analyticOrderNatAt
    _ Complex.finrank_real_complex (complexHomologicalOrientation B) hs
    (chartAt ℂ) e (fun _ ↦ Complex.orientation) (fun z _ ↦ mem_chart_source ℂ z)
    hZ he ?_ ?_ ?_
  · exact fun z _ ↦ Eventually.of_forall fun _ hx ↦
      VectorBundleOrientation.mapOrientation_reindex_complex_eq_orientation _ (e z) hx
  · exact fun z _ ↦ localHomologyMap_complexHomologicalOrientation_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ∞) z) (mem_chart_source ℂ z)
  · exact fun z hz ↦ (analyticAt_symm_curveChart_iff z (mem_chart_source ℂ z)).mpr (ha z hz)

end ComplexGeometry
