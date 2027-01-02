module

import ComplexGeometry.Surface.Divisor.Component.RegularComponentPoints
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.AnalyticSet.Component.ComponentRegularLocus
import ComplexGeometry.AnalyticSet.Smooth.SmoothDisjointUnion
import ComplexGeometry.Surface.Resolution.SingularCurvePoints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A smooth point in a prescribed open of a component away from finitely many points
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {S : Set X} {x : X}

namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E S)

include h in
theorem exists_regular_component_of_open [T2Space X] (d : Module.finrank ℂ E = 2)
    (hk : IsCompact S) {C : Set X} (hc : C ∈ analyticComponents E S)
    {Z W : Set X} (hf : (Z ∩ S).Finite) (ho : IsOpen W) (hn : (C ∩ W).Nonempty) :
    ∃ x, x ∈ C ∧ x ∈ W ∧ x ∈ hypersurfaceRegularLocus E S ∧ x ∉ Z := by
  obtain ⟨x,hx,hw⟩ := hn
  have hx' : x ∈ closure (C ∩ hypersurfaceRegularLocus E S) := by
    rw [h.closure_inter_component hc]; exact hx
  obtain ⟨y,hy,hc',hr⟩ := mem_closure_iff.mp hx' W ho hw
  have hs : IsHolomorphicSliceAt ℂ ℂ E (C ∩ W) y := by
    apply ((h.slice_iff_mem_regularLocus d hr.1).mpr hr).congr
    filter_upwards [ho.mem_nhds hy,h.eventually_eq_component hc hc' hr] with z hz he
    exact ⟨fun h ↦ he.mpr h.1,fun h ↦ ⟨he.mp h,hz⟩⟩
  have hi := hs.infinite_of_mem ⟨hc',hy⟩
  have ht := hf.union (h.finite_singularOn d hk)
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (fun hs ↦ hi (ht.subset hs))
  have hzS := hc.1.2 hz.1
  exact ⟨z,hz.1,hz.2,by_contra fun hnr ↦ hz' (.inr ⟨hzS,hzS,hnr⟩),
    fun he ↦ hz' (.inl ⟨he,hzS⟩)⟩

end IsAnalyticHypersurface

end ComplexGeometry
