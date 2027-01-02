module

import ComplexGeometry.AnalyticSet.Component.IrreducibleCover
import ComplexGeometry.AnalyticSet.Component.IrreducibleOpen
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic

/-!
# Components of a compact hypersurface inside an open neighborhood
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
theorem analyticComponents_onOpen (hk : IsCompact S) {U : Opens X} (hi : S ⊆ U) :
    analyticComponents E ((Subtype.val : U → X) ⁻¹' S) =
      range (fun C : ↥(analyticComponents E S) ↦ (Subtype.val : U → X) ⁻¹' C.val) := by
  let : Finite ↥(analyticComponents E S) := (h.finite_analyticComponents hk).to_subtype
  apply analyticComponents_eq_range
  · exact fun C ↦ C.property.1.1.onOpen (C.property.1.2.trans hi)
  · intro C D he
    have hs : C.val ⊆ D.val :=
      fun x hx ↦ he (show (⟨x,hi (C.property.1.2 hx)⟩ : U) ∈ Subtype.val ⁻¹' C.val from hx)
    exact Subtype.ext (Subset.antisymm hs (C.property.2 D.property.1 hs))
  · ext x
    simp only [mem_iUnion,mem_preimage]
    constructor
    · rintro ⟨C,hx⟩
      exact C.property.1.2 hx
    · intro hx
      have ha : x.val ∈ ⋃ T ∈ analyticComponents E S, T := by
        rw [h.iUnion_analyticComponents]
        exact hx
      obtain ⟨T,ht,hx⟩ := mem_iUnion₂.mp ha
      exact ⟨⟨T,ht⟩,hx⟩

end IsAnalyticHypersurface

end ComplexGeometry
