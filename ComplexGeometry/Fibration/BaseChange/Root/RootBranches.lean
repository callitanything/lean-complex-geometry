module

import ComplexGeometry.Fibration.BaseChange.Root.RootBaseChange
import ComplexGeometry.Manifold.Covering.Lift.CoverSheets
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.LineBundle.Root.Presentation.Projection

/-!
# Local splitting of the power base change into holomorphic graphs
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)

theorem hasLocalSheets [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    HasLocalSheets E D.projection D.multiplicity := by
  exact hasLocalSheets_of_card_fiber D.isLocalDiffeomorph_projection
    D.isCoveringMap_projection D.positive D.card_projection

theorem exists_branches [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] (x : M) :
    ∃ (U : Set M) (σ : Fin D.multiplicity → M → D.Cover), IsOpen U ∧ x ∈ U ∧
      (∀ i, IsLocalDiffeomorphOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (σ i) U) ∧
      ∀ y ∈ U, (∀ i, D.projection (σ i y) = y) ∧
        (∀ z : ℂ, z ^ D.multiplicity = f y ↔ ∃ i, z = D.parameter (σ i y)) ∧
        (f y ≠ 0 → Injective fun i ↦ D.parameter (σ i y)) := by
  obtain ⟨U, σ, hU, hx, hσ, hsheet⟩ := D.hasLocalSheets x
  refine ⟨U, σ, hU, hx, hσ, ?_⟩
  intro y hy
  obtain ⟨e, he⟩ := hsheet y hy
  have hp (i : Fin D.multiplicity) : D.projection (σ i y) = y := by
    rw [← he i]
    exact (e i).property
  refine ⟨hp, ?_, ?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨r, hr⟩ := D.surjective_toBaseChange ⟨(y, z), hz⟩
      have hbase : D.projection r = y := congrArg Prod.fst (congrArg Subtype.val hr)
      have hparam : D.parameter r = z := congrArg Prod.snd (congrArg Subtype.val hr)
      obtain ⟨i, hi⟩ := e.surjective ⟨r, hbase⟩
      exact ⟨i, hparam.symm.trans (congrArg D.parameter ((congrArg Subtype.val hi).symm.trans (he i)))⟩
    · rintro ⟨i, rfl⟩
      rw [D.parameter_pow, hp i]
  · intro hy0 i j hij
    change D.parameter (σ i y) = D.parameter (σ j y) at hij
    apply e.injective
    apply Subtype.ext
    rw [he i, he j]
    apply D.injOn_toBaseChange
    · intro hz
      exact hy0 (by rw [← hp i, ← D.parameter_pow, hz, zero_pow D.positive.ne'])
    · intro hz
      exact hy0 (by rw [← hp j, ← D.parameter_pow, hz, zero_pow D.positive.ne'])
    · apply Subtype.ext
      change (D.projection (σ i y), D.parameter (σ i y)) =
        (D.projection (σ j y), D.parameter (σ j y))
      rw [hp i, hp j, hij]

end RootPresentation

end ComplexGeometry
