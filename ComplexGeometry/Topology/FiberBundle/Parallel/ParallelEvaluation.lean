module

import ComplexGeometry.Topology.FiberBundle.Invariant.InvariantTransport
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelFiberClasses
import ComplexGeometry.Topology.FiberBundle.Transport.TransportPullback

/-!
# Evaluation of parallel families at a point
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace RationalCohomology

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {p : C(X, B)} {U : Opens B} {n : ℕ}

namespace HasLocalProducts

variable [T2Space X] [PathConnectedSpace U]
  (h : HasLocalProducts (p.restrictPreimage U))
  (hk : ∀ a : U, IsCompact (p ⁻¹' {a.val}))

include h hk

/-- Every monodromy-invariant class extends uniquely to a parallel family.
No restriction on the homotopy type of the open set is needed. -/
theorem existsUnique_parallel {a : U} {α : RationalCohomology ↥(p ⁻¹' {a.val}) n}
    (hf : α ∈ invariantFiberClasses p a n) :
    ∃! c : parallelFiberClasses p U n, evaluateFiber p a n c = α := by
  classical
  let : CompactSpace ↥(p ⁻¹' {a.val}) := isCompact_iff_compactSpace.mp (hk a)
  let γ (b : U) : Path b a := PathConnectedSpace.somePath b a
  let T (b : U) : FiberPathLift p ((γ b).map continuous_subtypeVal) :=
    (h.nonempty_transport_on_path (γ b)).some
  let c (b : U) := pullback (T b).last n α
  have hc : c ∈ parallelFiberClasses p U n := by
    apply mem_parallelFiberClasses_iff.mpr
    intro b d δ S
    let : CompactSpace ↥(p ⁻¹' {b.val}) := isCompact_iff_compactSpace.mp (hk b)
    let R := (h.nonempty_transport_on_path (δ.trans (γ d))).some
    let e := Path.map_trans δ (γ d) continuous_subtypeVal
    let R' := cast (congrArg (FiberPathLift p) e) R
    have cast_last {κ η : Path b.val a.val} (eq : κ = η) (Q : FiberPathLift p κ) :
        pullback (cast (congrArg (FiberPathLift p) eq) Q).last n α =
          pullback Q.last n α := by
      cases eq
      rfl
    have hR : pullback R'.last n α = pullback R.last n α := cast_last e R
    have hcomp := S.pullback_last_trans (T d) R' α
    have hind := h.pullback_last_eq_of_invariant hf (δ.trans (γ d)) (γ b) R (T b)
    change pullback S.last n (pullback (T d).last n α) = pullback (T b).last n α
    exact hcomp.symm.trans (hR.trans hind)
  let C : parallelFiberClasses p U n := ⟨c, hc⟩
  have hC : evaluateFiber p a n C = α := (mem_invariantFiberClasses_iff.mp hf) (γ a) (T a)
  refine ⟨C, hC, ?_⟩
  intro D hD
  apply h.injective_evaluateFiber a n
  exact hD.trans hC.symm

theorem range_evaluateFiber (a : U) (n : ℕ) :
    LinearMap.range (evaluateFiber p a n) = invariantFiberClasses p a n := by
  ext α
  constructor
  · rintro ⟨c, rfl⟩
    exact evaluateFiber_mem_invariant a c
  · intro hα
    obtain ⟨c, hc, _⟩ := h.existsUnique_parallel hk hα
    exact ⟨c, hc⟩

theorem finrank_parallelFiberClasses (a : U) (n : ℕ) :
    Module.finrank ℚ (parallelFiberClasses p U n) =
      Module.finrank ℚ (invariantFiberClasses p a n) := by
  have he := (LinearEquiv.ofInjective (evaluateFiber p a n) (h.injective_evaluateFiber a n)).finrank_eq
  rw [h.range_evaluateFiber hk a n] at he
  exact he

end HasLocalProducts

end ComplexGeometry
