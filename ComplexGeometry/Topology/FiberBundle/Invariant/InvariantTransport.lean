module

import ComplexGeometry.Topology.FiberBundle.Transport.TransportPullback
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeInvariants
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeTransport

/-!
# Transporting an invariant class to the other fibers
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace RationalCohomology

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {p : C(X, B)} {U : Opens B} {n : ℕ}

namespace HasLocalProducts

variable (h : HasLocalProducts (p.restrictPreimage U))

include h in
theorem nonempty_transport_on_path {a b : U} (γ : Path a b) :
    Nonempty (FiberPathLift p (γ.map continuous_subtypeVal)) := by
  obtain ⟨S⟩ := h.nonempty_fiberPathLift γ
  obtain ⟨T, _⟩ := S.exists_from_tube
  exact ⟨T⟩

include h in
/-- For an invariant class, transport back to a different fiber is independent
of the path and its lift. -/
theorem pullback_last_eq_of_invariant [T2Space X] {a b : U}
    [CompactSpace ↥(p ⁻¹' {a.val})]
    {α : RationalCohomology ↥(p ⁻¹' {a.val}) n}
    (hf : α ∈ invariantFiberClasses p a n) (γ δ : Path b a)
    (T : FiberPathLift p (γ.map continuous_subtypeVal))
    (S : FiberPathLift p (δ.map continuous_subtypeVal)) :
    pullback T.last n α = pullback S.last n α := by
  obtain ⟨R⟩ := h.nonempty_transport_on_path γ.symm
  obtain ⟨L⟩ := h.nonempty_transport_on_path (γ.symm.trans γ)
  obtain ⟨M⟩ := h.nonempty_transport_on_path (γ.symm.trans δ)
  have hL := (mem_invariantFiberClasses_iff.mp hf) (γ.symm.trans γ) L
  have hM := (mem_invariantFiberClasses_iff.mp hf) (γ.symm.trans δ) M
  have cast_last {κ η : Path a.val a.val} (e : κ = η) (Q : FiberPathLift p κ) :
      pullback (cast (congrArg (FiberPathLift p) e) Q).last n α = pullback Q.last n α := by
    cases e
    rfl
  let eL := Path.map_trans γ.symm γ continuous_subtypeVal
  let eM := Path.map_trans γ.symm δ continuous_subtypeVal
  let L' := cast (congrArg (FiberPathLift p) eL) L
  let M' := cast (congrArg (FiberPathLift p) eM) M
  have hLe : pullback L'.last n α = α := (cast_last eL L).trans hL
  have hMe : pullback M'.last n α = α := (cast_last eM M).trans hM
  have tL := R.pullback_last_trans T L' α
  have tM := R.pullback_last_trans S M' α
  apply R.injective_pullback_last n
  exact tL.symm.trans (hLe.trans (hMe.symm.trans tM))

end HasLocalProducts

end ComplexGeometry
