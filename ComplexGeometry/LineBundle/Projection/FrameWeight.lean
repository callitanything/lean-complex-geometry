module

import ComplexGeometry.LineBundle.Tensor.Local
public import ComplexGeometry.LineBundle.Pullback.Basic
public import ComplexGeometry.LineBundle.Section.Operations
public import ComplexGeometry.Manifold.SectionWeight.WeightDescent

/-!
# From powers of a line to functions of a specified weight
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E X Y G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y]
  [Group G] {A : G → X → X} {χ : G →* ℂˣ} {π : X → Y}
  {L : LineCocycle E Y ι} (hπ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ π)
  (v : (L.pullback hπ.contMDiff).sections) (hv : ∀ x, v.val x ≠ 0)
  (hover : ∀ g, π ∘ A g = π) (hχ : ∀ g x, v.val (A g x) = (χ g : ℂ) * v.val x)

/-- Multiply the pullback by the power of the chosen frame. -/
def toFrameWeight (i : ℤ) : (L.power (-i)).sections →ₗ[ℂ] weightFunctions E A χ i where
  toFun t := ⟨fun x ↦ v.val x ^ i * t.val (π x), by
    apply mem_weightFunctions_iff.mpr
    constructor
    · have ht := ((L.power (-i)).pullbackSections hπ.contMDiff t).property
      change (t.val ∘ π) ∈ ((L.power (-i)).pullback hπ.contMDiff).sections at ht
      rw [pullback_power] at ht
      have h := (L.pullback hπ.contMDiff).mul_mem_power
        ((L.pullback hπ.contMDiff).zpow_mem_power v.property hv i) ht
      rw [add_neg_cancel, power_zero_mem_iff] at h
      exact h
    · intro g x
      have he : π (A g x) = π x := congrFun (hover g) x
      rw [hχ, he, mul_zpow, mul_assoc]⟩
  map_add' t u := by
    apply Subtype.ext
    funext x
    exact mul_add _ _ _
  map_smul' c t := by
    apply Subtype.ext
    funext x
    exact mul_left_comm _ c _

theorem toFrameWeight_apply {i : ℤ} (t : (L.power (-i)).sections) (x : X) :
    (toFrameWeight hπ v hv hover hχ i t).val x = v.val x ^ i * t.val (π x) := rfl

theorem injective_toFrameWeight (hs : Surjective π) (i : ℤ) :
    Injective (toFrameWeight hπ v hv hover hχ i) := by
  intro t u h
  apply Subtype.ext
  funext y
  obtain ⟨x,rfl⟩ := hs y
  exact mul_left_cancel₀ (zpow_ne_zero i (hv x)) (congrFun (congrArg Subtype.val h) x)

end ComplexGeometry.LineCocycle
