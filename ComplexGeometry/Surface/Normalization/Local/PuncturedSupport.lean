module

import ComplexGeometry.Surface.Resolution.SingularSupport
import ComplexGeometry.Divisor.Reduced.ReducedDivision
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Divisor.Multiplicity.SmoothSupportAt
import ComplexGeometry.LineBundle.Section.FiniteMultiplicity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The nonsmooth locus of an analytic hypersurface on a surface is closed and discrete
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module
universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {ι : Type u}
  {L : LineCocycle E X ι} {s : L.sections}

namespace LineCocycle

variable (d : finrank ℂ E = 2) (hd : Dense {x | s.val x ≠ 0})

include d hd in
theorem eventually_hasSmoothSupportAt (x : X) :
    ∀ᶠ y in 𝓝[≠] x, HasSmoothSupportAt s y := by
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  let := FiniteDimensional.proper ℂ E
  let := ChartedSpace.locallyCompactSpace E X
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  have hf := finite_nonsmoothSupport_on (s := s) e hK
    (fun y _ ↦ multiplicityAt_ne_top_of_dense hd y)
  have ho := (hf.sdiff (t := {x})).isClosed.isOpen_compl
  have hu : x ∈ ({x ∈ K | ¬ HasSmoothSupportAt s x} \ {x})ᶜ := fun h ↦ h.2 rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu),mem_nhdsWithin_of_mem_nhds hx,
    self_mem_nhdsWithin] with y hy hy' hne
  exact of_not_not fun hn ↦ hy ⟨⟨hy',hn⟩,hne⟩

include d hd in
theorem isDiscrete_nonsmoothSupport : IsDiscrete {x | ¬ HasSmoothSupportAt s x} := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  have hh := eventually_hasSmoothSupportAt d hd x
  rw [eventually_nhdsWithin_iff] at hh
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp hh
  refine ⟨V,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hv,hx⟩)⟩
  intro y hy
  exact of_not_not fun hn ↦ hy.2 (hV hy.1 hn)

end LineCocycle

theorem IsAnalyticHypersurface.eventually_slice_surface {S : Set X}
    (h : IsAnalyticHypersurface E S) (d : finrank ℂ E = 2) (x : X) :
    ∀ᶠ y in 𝓝[≠] x, y ∈ S → IsHolomorphicSliceAt ℂ ℂ E S y := by
  obtain ⟨L,t,ht⟩ := h.exists_reduced_section
  have he : {y | t.val y = 0} = S := Set.ext (fun y ↦ ht.eq_zero_iff y)
  rw [← he]
  exact LineCocycle.eventually_hasSmoothSupportAt d ht.dense_nonzero x

end ComplexGeometry
