module

public import Mathlib.Topology.Sets.Opens

/-!
# Extension of a section by zero

A function on an open set is extended by zero to state conditions near a
point of the whole space. The values off the open set play no role.
Forms of all degrees use the same definition.
-/

@[expose] public noncomputable section

open Filter TopologicalSpace
open scoped Topology Classical

namespace ComplexGeometry.HolomorphicDeRham

variable {X F : Type*} [TopologicalSpace X] [Zero F] {U V : Opens X} {x : X}

/-- Extension by zero from an open set. -/
def representative (s : U → F) (x : X) : F :=
  if h : x ∈ U then s ⟨x,h⟩ else 0

theorem representative_apply (s : U → F) (hx : x ∈ U) :
    representative s x = s ⟨x,hx⟩ := dite_eq_left hx

/-- Near a point of the open set only the values there matter. -/
theorem representative_eventuallyEq {s : U → F} {α : X → F}
    (h : ∀ y : U, s y = α y) (hx : x ∈ U) : representative s =ᶠ[𝓝 x] α := by
  filter_upwards [U.isOpen.eventually_mem hx] with y hy
  rw [representative_apply _ hy,h]

theorem representative_restrict (s : V → F) (h : U ≤ V) (hx : x ∈ U) :
    representative (fun y : U ↦ s ⟨y.val,h y.property⟩) =ᶠ[𝓝 x] representative s :=
  representative_eventuallyEq (fun y ↦ (representative_apply s (h y.property)).symm) hx

end ComplexGeometry.HolomorphicDeRham
