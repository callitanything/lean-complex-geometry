module

import ComplexGeometry.Surface.Divisor.Component.RegularComponentPoints
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.AnalyticSet.Component.ComponentRegularLocus
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Choosing a smooth point on each component with one prescribed point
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

variable [T1Space X] (d : Module.finrank ℂ E = 2)
  (hr : x ∈ hypersurfaceRegularLocus E S) {Z : Set X} (hf : (Z ∩ S).Finite) (hx : x ∉ Z)

include h d hr hf hx in
theorem exists_marked_centers :
    ∃ a : ↥(analyticComponents E S) → X, x ∈ range a ∧ Injective a ∧
      ∀ C, a C ∈ C.val ∧ a C ∈ hypersurfaceRegularLocus E S ∧ a C ∉ Z := by
  classical
  have hh (C : ↥(analyticComponents E S)) :
      ∃ y, y ∈ C.val ∧ y ∈ hypersurfaceRegularLocus E S ∧ y ∉ Z ∧ (x ∈ C.val → y = x) := by
    by_cases hc : x ∈ C.val
    · exact ⟨x,hc,hr,hx,fun _ ↦ rfl⟩
    have hn := h.infinite_regular_component C.property d
    obtain ⟨y,hy,hz⟩ := not_subset.mp (fun hs ↦ hn (hf.subset hs))
    exact ⟨y,hy.1,hy.2,fun he ↦ hz ⟨he,hy.2.1⟩,fun he ↦ (hc he).elim⟩
  choose a ha using hh
  have hC : x ∈ ⋃ T ∈ analyticComponents E S, T := by
    rw [h.iUnion_analyticComponents]
    exact hr.1
  obtain ⟨C,hc,hxc⟩ := mem_iUnion₂.mp hC
  refine ⟨a,⟨⟨C,hc⟩,(ha ⟨C,hc⟩).2.2.2 hxc⟩,?_,fun i ↦
    ⟨(ha i).1,(ha i).2.1,(ha i).2.2.1⟩⟩
  intro i j he
  exact Subtype.ext (h.eq_component_of_regular i.property j.property (ha i).2.1 (ha i).1
    (he.symm ▸ (ha j).1))

end IsAnalyticHypersurface

end ComplexGeometry
