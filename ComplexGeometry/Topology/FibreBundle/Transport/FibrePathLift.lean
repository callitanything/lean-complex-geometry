module

public import Mathlib.Topology.Homotopy.Path

/-!
# Transport along a path by a family of fibre parametrizations
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {a b c : B} {γ : Path a b}

/-- A continuous family of bijections from the initial fibre to the fibres
over a path, with the identity as initial value. -/
structure FibrePathLift (p : C(X, B)) {a b : B} (γ : Path a b) where
  lift : C(I × ↥(p ⁻¹' {a}), X)
  start : ∀ x, lift (0, x) = x.val
  bij : ∀ t, BijOn (fun x ↦ lift (t, x)) univ (p ⁻¹' {γ t})

namespace FibrePathLift

theorem over (T : FibrePathLift p γ) (t : I) (x : ↥(p ⁻¹' {a})) :
    p (T.lift (t, x)) = γ t := by
  exact (T.bij t).1 (mem_univ x)

/-- Endpoint map between the two fibres. -/
def last (T : FibrePathLift p γ) : C(↥(p ⁻¹' {a}), ↥(p ⁻¹' {b})) :=
  ⟨fun x ↦ ⟨T.lift (1, x), (T.over 1 x).trans γ.target⟩,
    (T.lift.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem homotopic_inclusion (T : FibrePathLift p γ) :
    (ContinuousMap.subtypeVal (p ⁻¹' {a})).Homotopic
      ((ContinuousMap.subtypeVal (p ⁻¹' {b})).comp T.last) := by
  exact ⟨⟨T.lift, T.start, fun _ ↦ rfl⟩⟩

end FibrePathLift

end ComplexGeometry
