module

import ComplexGeometry.Topology.FiberBundle.Invariant.InvariantLifts
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import ComplexGeometry.Topology.FiberBundle.Transport.FiberMonodromy

/-!
# Invariant rational cohomology of a fiber
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

namespace HasLocalProducts

open RationalCohomology

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
    {p : C(X, B)} (h : HasLocalProducts p)

/-- Rational cohomology classes fixed by the dual of each monodromy operator. -/
def invariantCohomology (a : B) [CompactSpace ↥(p ⁻¹' {a})] (n : ℕ) :
    Submodule ℚ (RationalCohomology ↥(p ⁻¹' {a}) n) :=
  (h.invariantPeriods a n).comap (periods _ n).toLinearMap

variable {a : B} [CompactSpace ↥(p ⁻¹' {a})] {n : ℕ}

theorem mem_invariantCohomology_iff {α : RationalCohomology ↥(p ⁻¹' {a}) n} :
    α ∈ h.invariantCohomology a n ↔
      ∀ g : FundamentalGroup B a, (periods _ n α).comp (h.monodromy a n g) = periods _ n α := by
  exact h.mem_invariantPeriods_iff

theorem mem_invariantCohomology_iff_lifts {α : RationalCohomology ↥(p ⁻¹' {a}) n} :
    α ∈ h.invariantCohomology a n ↔
      ∀ (γ : Path a a) (T : FiberPathLift p γ), pullback T.last n α = α := by
  change periods _ n α ∈ h.invariantPeriods a n ↔ _
  rw [h.mem_invariantPeriods_iff_paths]
  constructor
  · intro hf γ T
    apply (periods _ n).injective
    rw [periods_pullback, ← h.pathAction_eq T n]
    exact hf γ
  · intro hf γ
    let T := (h.nonempty_fiberPathLift γ).some
    rw [h.pathAction_eq T n, ← periods_pullback, hf γ T]

theorem pullback_mem_invariantCohomology (α : RationalCohomology X n) :
    pullback (ContinuousMap.subtypeVal (p ⁻¹' {a})) n α ∈ h.invariantCohomology a n := by
  change periods _ n (pullback (ContinuousMap.subtypeVal (p ⁻¹' {a})) n α) ∈
    h.invariantPeriods a n
  rw [periods_pullback]
  exact h.restriction_mem_invariantPeriods (periods X n α)

end HasLocalProducts

end ComplexGeometry
