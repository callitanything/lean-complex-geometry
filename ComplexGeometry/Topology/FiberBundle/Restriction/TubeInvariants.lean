module

import ComplexGeometry.Topology.FiberBundle.Restriction.TubeTransport
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomeomorph
public import ComplexGeometry.Topology.FiberBundle.Invariant.InvariantCohomology
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.TubeHomeomorph

/-!
# Monodromy invariants on the original fiber of a restricted map
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {U : Opens B} {a b : U} {γ : Path a b}

open RationalCohomology

/-- Classes on the original fiber fixed by transport along loops in the specified
open set of the base. -/
def invariantFiberClasses (p : C(X, B)) {U : Opens B} (a : U) (n : ℕ) :
    Submodule ℚ (RationalCohomology ↥(p ⁻¹' {a.val}) n) := by
  exact {
    carrier := {α | ∀ (γ : Path a a)
      (T : FiberPathLift p (γ.map continuous_subtypeVal)), pullback T.last n α = α}
    zero_mem' := by
      intro γ T
      exact map_zero (pullback T.last n)
    add_mem' := by
      intro α β hα hβ γ T
      rw [map_add, hα γ T, hβ γ T]
    smul_mem' := by
      intro r α hα γ T
      rw [map_smul, hα γ T] }

theorem mem_invariantFiberClasses_iff {n : ℕ} {α : RationalCohomology ↥(p ⁻¹' {a.val}) n} :
    α ∈ invariantFiberClasses p a n ↔ ∀ (γ : Path a a)
      (T : FiberPathLift p (γ.map continuous_subtypeVal)), pullback T.last n α = α := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pullback by the tautological homeomorphism carries the monodromy invariants
of the restricted map to the invariant classes on the original fiber. -/
theorem HasLocalProducts.mem_invariantCohomology_iff_tube [T2Space X]
    (h : HasLocalProducts (p.restrictPreimage U)) [CompactSpace ↥(p.restrictPreimage U ⁻¹' {a})]
    {n : ℕ} {α : RationalCohomology ↥(p.restrictPreimage U ⁻¹' {a}) n} :
    α ∈ h.invariantCohomology a n ↔
      homeomorphPullback (tubeFiberHomeomorph p.continuous a) n α ∈ invariantFiberClasses p a n := by
  let e : ↥(p ⁻¹' {a.val}) ≃ₜ ↥(p.restrictPreimage U ⁻¹' {a}) :=
    tubeFiberHomeomorph p.continuous a
  change α ∈ h.invariantCohomology a n ↔
    pullback e.toContinuousMap n α ∈ invariantFiberClasses p a n
  rw [h.mem_invariantCohomology_iff_lifts, mem_invariantFiberClasses_iff]
  constructor
  · intro hh γ T
    obtain ⟨S, hS⟩ := T.exists_in_tube
    rw [pullback_comp_apply, ← hS, ← pullback_comp_apply, hh γ S]
  · intro hh γ S
    obtain ⟨T, hT⟩ := S.exists_from_tube
    apply injective_homeomorph_pullback e n
    rw [pullback_comp_apply, hT, ← pullback_comp_apply, hh γ T]

end ComplexGeometry
