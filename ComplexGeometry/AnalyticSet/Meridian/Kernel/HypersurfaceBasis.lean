module

import ComplexGeometry.AnalyticSet.Meridian.Kernel.HypersurfaceKernel
import ComplexGeometry.Divisor.Meridian.TransverseBasis
import ComplexGeometry.Divisor.Meridian.MeridianUniqueness
public import ComplexGeometry.Divisor.Meridian.IntrinsicMeridians
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.Divisor.Component.ComponentLocus

/-!
# Meridian bases indexed by the analytic components of the deleted set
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

variable [ConnectedSpace M] [T2Space M] [CompactSpace M] (hb : bettiNumber M 2 = 0)
include hb

theorem subsingleton_componentMeridians {S : Set M} (hs : S ∈ analyticComponents E Z) :
    (componentMeridians E Z V S).Subsingleton := by
  classical
  have hk : IsCompact Z := h.isAnalyticSubset.isClosed.isCompact
  let : Finite (analyticComponents E Z) := (h.finite_analyticComponents hk).to_subtype
  let D := h.nonempty_componentSections.some
  have hV : ∀ x, x ∈ V ↔ ∀ i, (D.sectionAt i).val x ≠ 0 := D.nonzero hv
  have hN : (V : Set M).Nonempty := h.nonempty_complement hv
  have hC : ∀ i, IsConnected (transverseLocus D.line D.sectionAt i) := D.connected
  have hD : (V : Set M)ᶜ ⊆ closure (⋃ i, transverseLocus D.line D.sectionAt i) := D.subset_closure hv
  let i : analyticComponents E Z := ⟨S, hs⟩
  have hh := subsingleton_transverseMeridians hV hN hC hD hb i
  simpa only [D.meridians_eq] using hh

theorem exists_basis_componentMeridians [Subsingleton (FirstHomology M)] :
    ∃ b : Module.Basis (analyticComponents E Z) ℤ (FirstHomology V),
      ∀ i, b i ∈ componentMeridians E Z V i.val := by
  classical
  have hk : IsCompact Z := h.isAnalyticSubset.isClosed.isCompact
  let : Finite (analyticComponents E Z) := (h.finite_analyticComponents hk).to_subtype
  let D := h.nonempty_componentSections.some
  have hV : ∀ x, x ∈ V ↔ ∀ i, (D.sectionAt i).val x ≠ 0 := D.nonzero hv
  have hN : (V : Set M).Nonempty := h.nonempty_complement hv
  have hC : ∀ i, IsConnected (transverseLocus D.line D.sectionAt i) := D.connected
  have hD : (V : Set M)ᶜ ⊆ closure (⋃ i, transverseLocus D.line D.sectionAt i) := D.subset_closure hv
  obtain ⟨b, hb'⟩ := exists_basis_transverseMeridians hV hN hC hD hb
  refine ⟨b, ?_⟩
  intro i
  rw [← D.meridians_eq i]
  exact hb' i

theorem exists_rationalBasis_componentMeridians (hb₁ : firstBettiNumber M = 0) :
    ∃ (u : analyticComponents E Z → FirstHomology V)
      (b : Module.Basis (analyticComponents E Z) ℚ (RationalHomology V 1)),
      (∀ i, u i ∈ componentMeridians E Z V i.val) ∧
      ∀ i, b i = IntegralHomology.toRational V 1 (u i) := by
  classical
  have hk : IsCompact Z := h.isAnalyticSubset.isClosed.isCompact
  let : Finite (analyticComponents E Z) := (h.finite_analyticComponents hk).to_subtype
  let D := h.nonempty_componentSections.some
  have hV : ∀ x, x ∈ V ↔ ∀ i, (D.sectionAt i).val x ≠ 0 := D.nonzero hv
  have hN : (V : Set M).Nonempty := h.nonempty_complement hv
  have hC : ∀ i, IsConnected (transverseLocus D.line D.sectionAt i) := D.connected
  have hD : (V : Set M)ᶜ ⊆ closure (⋃ i, transverseLocus D.line D.sectionAt i) := D.subset_closure hv
  obtain ⟨u, b, hu, hbu⟩ := exists_rationalBasis_transverseMeridians hV hN hC hD hb hb₁
  refine ⟨u, b, ?_, hbu⟩
  intro i
  rw [← D.meridians_eq i]
  exact hu i

theorem firstBettiNumber_compl_eq_card (hb₁ : firstBettiNumber M = 0) :
    firstBettiNumber V = (Nat.card (analyticComponents E Z) : ℕ∞) := by
  classical
  have hk : IsCompact Z := h.isAnalyticSubset.isClosed.isCompact
  let : Finite (analyticComponents E Z) := (h.finite_analyticComponents hk).to_subtype
  let D := h.nonempty_componentSections.some
  have hV : ∀ x, x ∈ V ↔ ∀ i, (D.sectionAt i).val x ≠ 0 := D.nonzero hv
  have hN : (V : Set M).Nonempty := h.nonempty_complement hv
  have hC : ∀ i, IsConnected (transverseLocus D.line D.sectionAt i) := D.connected
  have hD : (V : Set M)ᶜ ⊆ closure (⋃ i, transverseLocus D.line D.sectionAt i) := D.subset_closure hv
  exact firstBettiNumber_eq_card_of_transverseLoci hV hN hC hD hb hb₁

end IsAnalyticHypersurface

end ComplexGeometry
