module

public import ComplexGeometry.Fibration.FibreCover.ComponentFibreEquiv

/-!
# Computing the degree before requiring a connected fibre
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
  {n : ℕ} {s : canonicalPower E (fibreTube hp.continuous U) n}
  {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

/-- The point above `y` already determines which level set contains it. -/
def componentFibrePointEquiv (y : ↥(p ⁻¹' {c.val})) :
    {x // componentFibreBase hp c a x = y} ≃
      {x // a.componentBase x = fibreToTube hp c y} := by
  refine ⟨fun x ↦ ⟨x.val.val, ?_⟩, fun x ↦ ⟨⟨x.val, ?_⟩, ?_⟩, ?_, ?_⟩
  · apply Subtype.ext
    change (a.componentBase x.val.val).val = y.val
    exact congrArg Subtype.val x.property
  · change tubeProjection hp.continuous U (a.componentBase x.val) = c
    rw [x.property]
    exact tubeProjection_fibreToTube hp c y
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

variable [T2Space M] [ConnectedSpace (fibreTube hp.continuous U)]

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem surjective_componentFibreBase :
    Surjective (componentFibreBase hp c a) := by
  intro y
  obtain ⟨x, hx⟩ := a.surjective_componentBase (fibreToTube hp c y)
  exact ⟨((componentFibrePointEquiv hp c a y).symm ⟨x, hx⟩).val,
    ((componentFibrePointEquiv hp c a y).symm ⟨x, hx⟩).property⟩

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem card_fibre_componentFibreBase (y : ↥(p ⁻¹' {c.val})) :
    Nat.card {x // componentFibreBase hp c a x = y} = Nat.card a.componentGroup := by
  exact (Nat.card_congr (componentFibrePointEquiv hp c a y)).trans
    (a.card_fibre_componentBase (fibreToTube hp c y))

end ComplexGeometry
