module

public import ComplexGeometry.Fibration.FiberCover.ComponentFiberEquiv

/-!
# Computing the degree before requiring a connected fiber
-/

@[expose] public noncomputable section

open Function Module Set IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {M B : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable (e : E ≃ₗ[ℂ] F × D) {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

variable {U : Opens B} (c : U)
  {n : ℕ} {s : canonicalPower E (fiberTube hp.continuous U) n}
  {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

/-- The point above `y` already determines which level set contains it. -/
def componentFiberPointEquiv (y : ↥(p ⁻¹' {c.val})) :
    {x // componentFiberBase hp c a x = y} ≃
      {x // a.componentBase x = fiberToTube hp c y} := by
  refine ⟨fun x ↦ ⟨x.val.val, ?_⟩, fun x ↦ ⟨⟨x.val, ?_⟩, ?_⟩, ?_, ?_⟩
  · apply Subtype.ext
    change (a.componentBase x.val.val).val = y.val
    exact congrArg Subtype.val x.property
  · change tubeProjection hp.continuous U (a.componentBase x.val) = c
    rw [x.property]
    exact tubeProjection_fiberToTube hp c y
  · apply Subtype.ext
    change (a.componentBase x.val).val = y.val
    exact congrArg Subtype.val x.property
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    rfl
  · intro x
    apply Subtype.ext
    rfl

variable [T2Space M] [ConnectedSpace (fiberTube hp.continuous U)]

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem surjective_componentFiberBase :
    Surjective (componentFiberBase hp c a) := by
  intro y
  obtain ⟨x, hx⟩ := a.surjective_componentBase (fiberToTube hp c y)
  exact ⟨((componentFiberPointEquiv hp c a y).symm ⟨x, hx⟩).val,
    ((componentFiberPointEquiv hp c a y).symm ⟨x, hx⟩).property⟩

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem card_fiber_componentFiberBase (y : ↥(p ⁻¹' {c.val})) :
    Nat.card {x // componentFiberBase hp c a x = y} = Nat.card a.componentGroup := by
  exact (Nat.card_congr (componentFiberPointEquiv hp c a y)).trans
    (a.card_fiber_componentBase (fiberToTube hp c y))

end ComplexGeometry
