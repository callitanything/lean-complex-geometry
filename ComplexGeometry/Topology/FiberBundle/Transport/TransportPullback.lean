module

import ComplexGeometry.Topology.Cohomology.Rational.RationalHomeomorph
import ComplexGeometry.Topology.Covering.Lift.LiftComposition
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import ComplexGeometry.Topology.FiberBundle.Transport.FiberPathLift

/-!
# Transport on cohomology along concatenated paths
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {a b c : B} {γ : Path a b}

open RationalCohomology

namespace FiberPathLift

variable [T2Space X] [CompactSpace ↥(p ⁻¹' {a})]

theorem isHomeomorph_last (T : FiberPathLift p γ) : IsHomeomorph T.last := by
  apply isHomeomorph_iff_continuous_bijective.mpr
  refine ⟨T.last.continuous, ?_, ?_⟩
  · intro x y hxy
    apply (T.bij 1).2.1 (mem_univ x) (mem_univ y)
    exact congrArg Subtype.val hxy
  · intro y
    have hy : y.val ∈ p ⁻¹' {γ 1} := by simpa only [γ.target] using y.property
    obtain ⟨x, _, hx⟩ := (T.bij 1).2.2 hy
    exact ⟨x, Subtype.ext hx⟩

theorem injective_pullback_last (T : FiberPathLift p γ) (n : ℕ) :
    Injective (pullback T.last n) := by
  let e := (T.isHomeomorph_last).homeomorph T.last
  have he : e.toContinuousMap = T.last := rfl
  simpa only [he] using injective_homeomorph_pullback e n

theorem pullback_last_trans {δ : Path b c} (T : FiberPathLift p γ) (S : FiberPathLift p δ)
    (R : FiberPathLift p (γ.trans δ)) {n : ℕ} (α : RationalCohomology ↥(p ⁻¹' {c}) n) :
    pullback R.last n α = pullback T.last n (pullback S.last n α) := by
  rw [pullback_eq_of_homotopic (T.last_trans S R) n]
  exact (pullback_comp_apply T.last S.last α).symm

end FiberPathLift

end ComplexGeometry
