module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Path
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# Paths preserving a finite list of vanishing conditions
-/

@[expose] public section

open Set Filter Metric
open scoped Topology unitInterval

namespace ComplexGeometry

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A path from `x` to `y` in `V`. At all points except the initial
parameter, exactly the functions vanishing at `y` vanish on the path. -/
def JoinedPreservingZeros (G : ι → X → ℂ) (V : Set X) (x y : X) : Prop :=
  ∃ γ : Path x y, (∀ t, γ t ∈ V) ∧ ∀ t, t ≠ 0 → ∀ i, G i (γ t) = 0 ↔ G i y = 0

theorem JoinedPreservingZeros.map {G : ι → Y → ℂ} {V : Set Y} {x y : X}
    {f : X → Y} (h : JoinedPreservingZeros (fun i ↦ G i ∘ f) (f ⁻¹' V) x y)
    (hf : Continuous f) : JoinedPreservingZeros G V (f x) (f y) := by
  obtain ⟨γ, hV, he⟩ := h
  exact ⟨γ.map hf, hV, he⟩

/-- The local path property used in the induction on dimension. -/
def HasVanishingPathsAt (G : ι → X → ℂ) (x : X) : Prop :=
  ∀ V ∈ 𝓝 x, ∀ᶠ y in 𝓝 x, JoinedPreservingZeros G V x y

end ComplexGeometry
