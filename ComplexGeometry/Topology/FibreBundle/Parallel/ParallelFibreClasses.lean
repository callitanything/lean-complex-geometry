module

public import ComplexGeometry.Topology.FibreBundle.Restriction.TubeInvariants

/-!
# Parallel families in rational cohomology
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace RationalCohomology

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {p : C(X, B)} {U : Opens B} {n : ℕ}

/-- A family of cohomology classes invariant under transport along paths in
the given open set of the base. We use the original level sets as fibres. -/
def parallelFibreClasses (p : C(X, B)) (U : Opens B) (n : ℕ) :
    Submodule ℚ (∀ a : U, RationalCohomology ↥(p ⁻¹' {a.val}) n) := by
  exact {
    carrier := {c | ∀ (a b : U) (γ : Path a b)
      (T : FibrePathLift p (γ.map continuous_subtypeVal)), pullback T.last n (c b) = c a}
    zero_mem' := by
      intro a b γ T
      exact map_zero (pullback T.last n)
    add_mem' := by
      intro c d hc hd a b γ T
      change pullback T.last n (c b + d b) = c a + d a
      rw [map_add, hc a b γ T, hd a b γ T]
    smul_mem' := by
      intro r c hc a b γ T
      change pullback T.last n (r • c b) = r • c a
      rw [map_smul, hc a b γ T] }

theorem mem_parallelFibreClasses_iff {c : ∀ a : U, RationalCohomology ↥(p ⁻¹' {a.val}) n} :
    c ∈ parallelFibreClasses p U n ↔ ∀ (a b : U) (γ : Path a b)
      (T : FibrePathLift p (γ.map continuous_subtypeVal)), pullback T.last n (c b) = c a := by
  rfl

/-- Evaluate at a single point. -/
def evaluateFibre (p : C(X, B)) {U : Opens B} (a : U) (n : ℕ) :
    parallelFibreClasses p U n →ₗ[ℚ] RationalCohomology ↥(p ⁻¹' {a.val}) n :=
  (LinearMap.proj a).comp (parallelFibreClasses p U n).subtype

theorem evaluateFibre_mem_invariant (a : U) (c : parallelFibreClasses p U n) :
    evaluateFibre p a n c ∈ invariantFibreClasses p a n := by
  exact (mem_parallelFibreClasses_iff.mp c.property) a a

/-- One value determines a parallel family on a path connected open set. -/
theorem HasLocalProducts.injective_evaluateFibre [PathConnectedSpace U]
    (h : HasLocalProducts (p.restrictPreimage U)) (a : U) (n : ℕ) :
    Injective (evaluateFibre p a n) := by
  intro c d he
  have ha : c.val a = d.val a := he
  apply Subtype.ext
  funext b
  let γ : Path b a := PathConnectedSpace.somePath b a
  let S := (h.nonempty_fibrePathLift γ).some
  obtain ⟨T, _⟩ := S.exists_from_tube
  have hc := (mem_parallelFibreClasses_iff.mp c.property) b a γ T
  have hd := (mem_parallelFibreClasses_iff.mp d.property) b a γ T
  calc
    c.val b = pullback T.last n (c.val a) := hc.symm
    _ = pullback T.last n (d.val a) := congrArg _ ha
    _ = d.val b := hd

end ComplexGeometry
