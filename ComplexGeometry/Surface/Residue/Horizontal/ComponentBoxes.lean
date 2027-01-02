module

import ComplexGeometry.Surface.Residue.Horizontal.ComponentCenters
import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalBoxExistence
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalBox
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.Surface.Divisor.Component.RegularComponentPoints
import ComplexGeometry.Surface.Resolution.SingularCurvePoints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Pairwise disjoint boxes assigned to the components of a fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

open scoped Function

variable [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (h : IsAnalyticHypersurface E (p ⁻¹' {b})) (hk : IsCompact (p ⁻¹' {b}))
  (hr : x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b})) {Z : Set X}
  (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite) (hx : x ∉ Z)

include h hk hr hz hf hx in
theorem exists_component_boxes (hp : Continuous p) (d : Module.finrank ℂ E = 2) :
    ∃ (a : ↥(analyticComponents E (p ⁻¹' {b})) → X) (H : ∀ i, HorizontalBox E p b (a i)),
      x ∈ range a ∧ Pairwise (Disjoint on fun i ↦ (H i).patch) ∧
      ∀ i, (H i).patch ⊆ Zᶜ ∧ (H i).patch ∩ p ⁻¹' {b} ⊆ i.val := by
  let I := ↥(analyticComponents E (p ⁻¹' {b}))
  let : Finite I := (h.finite_analyticComponents hk).to_subtype
  obtain ⟨a,ha,hi,hm⟩ := h.exists_marked_centers d hr hf hx
  obtain ⟨W,hw,hd⟩ := (finite_range a).t2_separation
  have ex (i : I) : ∃ H : HorizontalBox E p b (a i),
      H.patch ⊆ W (a i) ∧ H.patch ⊆ Zᶜ ∧ H.patch ∩ p ⁻¹' {b} ⊆ i.val := by
    obtain ⟨hai,hri,hzi⟩ := hm i
    have hs := (h.slice_iff_mem_regularLocus d hri.1).mpr hri
    obtain ⟨H,hH⟩ := hs.exists_horizontalBox hp.continuousAt hri.1
      (inter_mem ((hw _).2.mem_nhds (hw _).1)
        (inter_mem (hz.isOpen_compl.mem_nhds hzi) (h.eventually_eq_component i.property hai hri)))
    exact ⟨H,fun _ hy ↦ (hH hy).1,fun _ hy ↦ (hH hy).2.1,
      fun _ hy ↦ (hH hy.1).2.2.mp hy.2⟩
  choose H hH using ex
  refine ⟨a,H,ha,fun i j hn ↦ ?_,fun i ↦ (hH i).2⟩
  exact (hd (mem_range_self i) (mem_range_self j) (hi.ne hn)).mono (hH i).1 (hH j).1

end ComplexGeometry
