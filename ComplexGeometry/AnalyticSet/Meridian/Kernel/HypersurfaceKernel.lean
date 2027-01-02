module

public import ComplexGeometry.Divisor.Meridian.IntrinsicMeridians
import ComplexGeometry.Divisor.Meridian.TransverseKernel
import ComplexGeometry.Divisor.Meridian.IndependentMeridians
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.Divisor.Component.ComponentLocus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The kernel on first homology of a hypersurface complement

The index set consists of the maximal irreducible analytic subsets.
Generation uses compactness only on the hypersurface.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {Z : Set M} {V : Opens M}

namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E Z) (hv : ∀ x, x ∈ V ↔ x ∉ Z)

include h hv

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem nonempty_complement [Nonempty M] : (V : Set M).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨f, hf, hne, hs⟩ := h x
  obtain ⟨y, hy, hys⟩ := (hne.and_eventually hs).exists
  refine ⟨y, (hv y).mpr ?_⟩
  intro hyZ
  exact hy (hys.mp hyZ)

theorem exists_componentMeridians_ker [ConnectedSpace M] (hk : IsCompact Z) :
    ∃ u : analyticComponents E Z → FirstHomology V,
      (∀ i, u i ∈ componentMeridians E Z V i.val) ∧
      (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))).ker =
        AddSubgroup.closure (Set.range u) := by
  classical
  let : Finite (analyticComponents E Z) := (h.finite_analyticComponents hk).to_subtype
  let D := h.nonempty_componentSections.some
  have hV : ∀ x, x ∈ V ↔ ∀ i, (D.sectionAt i).val x ≠ 0 := D.nonzero hv
  have hd : (V : Set M)ᶜ ⊆ closure (⋃ i, transverseLocus D.line D.sectionAt i) := D.subset_closure hv
  obtain ⟨u, hu, hker⟩ := exists_transverseMeridians_ker hV (h.nonempty_complement hv)
    D.connected hd
  refine ⟨u, ?_, hker⟩
  intro i
  rw [← D.meridians_eq i]
  exact hu i

theorem card_le_firstBettiNumber [T2Space M] [CompactSpace M] (hb : bettiNumber M 2 = 0) :
    (Nat.card (analyticComponents E Z) : ℕ∞) ≤ firstBettiNumber V := by
  classical
  have hk : IsCompact Z := h.isAnalyticSubset.isClosed.isCompact
  let : Finite (analyticComponents E Z) := (h.finite_analyticComponents hk).to_subtype
  let D := h.nonempty_componentSections.some
  have hV : ∀ x, x ∈ V ↔ ∀ i, (D.sectionAt i).val x ≠ 0 := D.nonzero hv
  have harcs : HasTransverseArcs D.line D.sectionAt :=
    hasTransverseArcs_iff_nonempty_transverseLocus.mpr (fun i ↦ (D.connected i).nonempty)
  exact harcs.card_le_firstBettiNumber hb hV

end IsAnalyticHypersurface

end ComplexGeometry
