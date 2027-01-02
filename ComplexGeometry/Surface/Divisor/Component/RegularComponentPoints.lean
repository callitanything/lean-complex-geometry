module

import ComplexGeometry.Surface.Resolution.SingularCurvePoints
import ComplexGeometry.Manifold.Embedding.SliceAtlas
import ComplexGeometry.AnalyticSet.Smooth.SmoothDisjointUnion
import ComplexGeometry.AnalyticSet.Component.ComponentRegularLocus
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Manifold.Immersion.ImmersionSlice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Infinitely many smooth points of the support on each component
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {S : Set X} {x : X}


omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem IsHolomorphicSliceAt.infinite_of_mem (h : IsHolomorphicSliceAt ℂ ℂ E S x)
    (hx : x ∈ S) : S.Infinite := by
  obtain ⟨c,hc⟩ := h.exists_embeddedChart
  have ht : c.target.Infinite :=
    infinite_of_mem_nhds _ (c.open_target.mem_nhds (c.map_source ⟨hc,hx⟩))
  intro hf
  apply ht
  exact (hf.image c.toFun).subset fun y hy ↦ ⟨c.invFun y,(c.map_target hy).2,c.right_inv hy⟩

namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E S) {C : Set X} (hc : C ∈ analyticComponents E S)

include h hc

theorem eventually_eq_component (hx : x ∈ C) (hr : x ∈ hypersurfaceRegularLocus E S) :
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ C :=
  h.eventually_eq_of_unique_component hc fun _ ht hn ht' ↦
    hn (h.eq_component_of_regular ht hc hr ht' hx)

theorem infinite_regular_component [T1Space X] (d : Module.finrank ℂ E = 2) :
    (C ∩ hypersurfaceRegularLocus E S).Infinite := by
  intro hf
  have he : C ∩ hypersurfaceRegularLocus E S = C :=
    hf.isClosed.closure_eq.symm.trans (h.closure_inter_component hc)
  obtain ⟨x,hx⟩ := hc.1.1.nonempty
  have hr : x ∈ hypersurfaceRegularLocus E S :=
    (show x ∈ C ∩ hypersurfaceRegularLocus E S from he.symm ▸ hx).2
  have hs := (h.slice_iff_mem_regularLocus d hr.1).mpr hr
  have ht : IsHolomorphicSliceAt ℂ ℂ E C x :=
    hs.congr ((h.eventually_eq_component hc hx hr).mono fun _ hi ↦ hi.symm)
  exact ht.infinite_of_mem hx (he ▸ hf)

end IsAnalyticHypersurface

end ComplexGeometry
