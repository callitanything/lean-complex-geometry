module

import ComplexGeometry.Surface.Inoue.Action.FiniteActions
public import Mathlib.Order.Filter.Finite
public import ComplexGeometry.Surface.Inoue.Group.Marking

/-!
# Local constancy of a realizable class of marked actions

The hypothesis about limits is required only for actions with a
nonzero translation and a dilation. A parameter can realize more
than one action, but they must be positively conjugate.
-/

public section

open Filter

namespace ComplexGeometry

open RealUpperAffine

variable {G B : Type*} [Group G] {l : Filter B} {t : B}
  {P : B → (G →* RealUpperAffine) → Prop}

theorem eventually_realizes_inoue_action
    (hm : ∀ᶠ b in l, ∃ σ, IsInoueAction σ ∧ P b σ)
    (hc : ∀ᶠ b in l, ∀ ρ σ, PositivelyConjugate ρ σ → P b ρ → P b σ)
    (hl : ∀ σ, HasExpansion σ → HasTranslation σ → (∃ᶠ b in l, P b σ) → P t σ)
    (hu : ∀ ρ σ, HasTranslation ρ → HasTranslation σ → P t ρ → P t σ →
      PositivelyConjugate ρ σ)
    {ρ : G →* RealUpperAffine} (hρ : HasTranslation ρ) (h : P t ρ) :
    ∀ᶠ b in l, P b ρ := by
  obtain ⟨S,hS,_,hs,hall⟩ := exists_four_inoue_actions G
  have he : ∀ᶠ b in l, ∀ σ ∈ S, P b σ → P t σ := by
    refine hS.eventually_all.mpr fun σ hσ ↦ ?_
    by_cases he : P t σ
    · exact Eventually.of_forall fun _ _ ↦ he
    have hn : ¬ ∃ᶠ b in l, P b σ := fun hf ↦ he (hl σ (hs σ hσ).1 (hs σ hσ).2 hf)
    exact (not_frequently.mp hn).mono fun _ h' h'' ↦ (h' h'').elim
  filter_upwards [hm,hc,he] with b hm' hc' he'
  obtain ⟨τ,hτ,ht⟩ := hm'
  obtain ⟨σ,hσ,hs'⟩ := hall τ hτ
  have hh := hc' _ _ hs'.symm ht
  exact hc' _ _ (hu _ _ (hs σ hσ).2 hρ (he' σ hσ hh) h) hh

end ComplexGeometry
