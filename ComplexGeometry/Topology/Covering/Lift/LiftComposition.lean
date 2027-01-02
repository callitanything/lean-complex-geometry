module

import ComplexGeometry.Topology.FiberBundle.Transport.LiftComparison
public import ComplexGeometry.Topology.FiberBundle.Transport.FiberPathLift

/-!
# Compatibility of fiber transport with paths and concatenation
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {a b c : B} {γ : Path a b}

namespace FiberPathLift

variable [T2Space X] [CompactSpace ↥(p ⁻¹' {a})]

theorem last_refl (T : FiberPathLift p (Path.refl a)) :
    T.last.Homotopic (ContinuousMap.id _) := by
  let H : C(I × ↥(p ⁻¹' {a}), X) :=
    ⟨fun z ↦ z.2.val, continuous_subtypeVal.comp continuous_snd⟩
  have h := T.homotopic_last (ContinuousMap.id _) (ContinuousMap.id _) H
    (fun t x ↦ by change p x.val = a; exact x.property) (fun _ ↦ rfl) (fun _ ↦ rfl)
  simpa using h

/-- Concatenating two paths composes the endpoint maps up to homotopy.
Only the initial fiber is required to be compact. -/
theorem last_trans {δ : Path b c} (T : FiberPathLift p γ) (S : FiberPathLift p δ)
    (R : FiberPathLift p (γ.trans δ)) :
    R.last.Homotopic (S.last.comp T.last) := by
  let H₁ : (ContinuousMap.subtypeVal (p ⁻¹' {a})).Homotopy
      ((ContinuousMap.subtypeVal (p ⁻¹' {b})).comp T.last) :=
    ⟨T.lift, T.start, fun _ ↦ rfl⟩
  let H₂ : (ContinuousMap.subtypeVal (p ⁻¹' {b})).Homotopy
      ((ContinuousMap.subtypeVal (p ⁻¹' {c})).comp S.last) :=
    ⟨S.lift, S.start, fun _ ↦ rfl⟩
  let H := H₁.trans (H₂.compContinuousMap T.last)
  have hp (t : I) (x : ↥(p ⁻¹' {a})) : p (H (t, x)) = (γ.trans δ) t := by
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    split_ifs
    · exact T.over _ _
    · exact S.over _ _
  have hh := R.homotopic_last (ContinuousMap.id _) (S.last.comp T.last) H.toContinuousMap
    hp (fun _ ↦ H.map_zero_left _) (fun _ ↦ H.map_one_left _)
  simpa using hh

end FiberPathLift

end ComplexGeometry
