module

import ComplexGeometry.Topology.Covering.Deck.CoverEquivalence
import ComplexGeometry.Topology.PuncturedSpace.SimplyConnected
public import ComplexGeometry.Fibration.PuncturedDisc.PuncturedRestriction
import ComplexGeometry.Manifold.Quotient.CommonQuotient
import ComplexGeometry.Topology.Covering.Deck.UniversalDeck
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedCharacter
public import Mathlib.Topology.Covering.Basic
import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# Biholomorphic conjugacy of punctured covering actions

A biholomorphism downstairs lifts to a conjugacy fixing the origin. It
identifies the entire complex determinant character of the two groups.
Conversely, an equivariant biholomorphism descends to the quotients.
-/

public section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace E Y]
  {p : {x : E // x ≠ 0} → X} {q : {x : E // x ≠ 0} → Y}
  (hc : IsCoveringMap p) (hs : Surjective p) (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p)
  (hc' : IsCoveringMap q) (hs' : Surjective q) (hq : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ q)
  (hd : 2 ≤ finrank ℂ E)

include hc hc' hs' in
theorem exists_punctured_deck_conjugacy (e : X ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ Y) :
    ∃ (F : E ≃ₜ E) (i : deck p ≃* deck q) (hf : Differentiable ℂ F)
      (hi : Differentiable ℂ F.symm) (hz : F 0 = 0),
      q ∘ restrictPunctured F hf hi hz = e ∘ p ∧
        ∀ g, F ∘ puncturedDeckExtension hp hd g = puncturedDeckExtension hq hd (i g) ∘ F ∧
          puncturedDeckCharacter hp hd g = puncturedDeckCharacter hq hd (i g) := by
  have := simplyConnectedSpace_punctured hd
  have := ChartedSpace.locallyPathConnectedSpace E {x : E // x ≠ 0}
  obtain ⟨x⟩ := (inferInstance : Nonempty {x : E // x ≠ 0})
  obtain ⟨y, he⟩ := hs' (e (p x))
  obtain ⟨f, _, hfe⟩ := exists_universal_cover_equivalence hc hc' e.toHomeomorph he
  obtain ⟨i, hig⟩ := exists_deck_equivalence_of_conjugacy e.toHomeomorph f hfe
  have hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f :=
    isLocalDiffeomorph_of_lift hq (fun z ↦ (hp z).comp _ _ (e.isLocalDiffeomorph _)) f.continuous hfe
  have hinv : p ∘ f.symm = e.symm ∘ q := by
    funext z
    have h : q (f (f.symm z)) = e (p (f.symm z)) := congrFun hfe (f.symm z)
    rw [f.apply_symm_apply] at h
    simp only [comp_apply, h, e.symm_apply_apply]
  have hi : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f.symm :=
    isLocalDiffeomorph_of_lift hp (fun z ↦ (hq z).comp _ _ (e.symm.isLocalDiffeomorph _))
      f.symm.continuous hinv
  obtain ⟨F, hF, hG, h₀, hval⟩ := exists_extension_punctured_automorphism hd f hf hi
  refine ⟨F, i, hF, hG, h₀, ?_, fun g ↦ ?_⟩
  · have hv : ⇑(restrictPunctured F hF hG h₀) = f := funext fun z ↦ Subtype.ext (hval z)
    rw [hv]
    exact hfe
  have hconj : F ∘ puncturedDeckExtension hp hd g =
      puncturedDeckExtension hq hd (i g) ∘ F := by
    funext z
    by_cases hz : z = 0
    · simp [hz, h₀]
    · let v : {x : E // x ≠ 0} := ⟨z, hz⟩
      change F (puncturedDeckExtension hp hd g v.val) =
        puncturedDeckExtension hq hd (i g) (F v.val)
      rw [puncturedDeckExtension_apply, hval, hig, hval, puncturedDeckExtension_apply]
  refine ⟨hconj, Units.ext ?_⟩
  have hj := congrArg (fun k : E → E ↦ jacobian k 0) hconj
  rw [jacobian_comp (hF _) (puncturedDeckExtension_differentiable hp hd g _),
    jacobian_comp (puncturedDeckExtension_differentiable hq hd (i g) _) (hF _), h₀,
    puncturedDeckExtension_zero, mul_comm _ (jacobian F 0)] at hj
  exact mul_left_cancel₀ (jacobian_ne_zero (e := F.toEquiv) hF hG 0) hj

include hc hs hc' hs' in
/-- A simultaneous conjugacy of the extended actions induces a
biholomorphism of the quotients. -/
theorem exists_diffeomorph_of_punctured_deck_conjugacy
    (F : E ≃ₜ E) (hf : Differentiable ℂ F) (hi : Differentiable ℂ F.symm) (hz : F 0 = 0)
    {I : Type*} {g : I → deck p} {k : I → deck q}
    (hg : Surjective g) (hk : Surjective k)
    (he : ∀ j, F ∘ puncturedDeckExtension hp hd (g j) =
      puncturedDeckExtension hq hd (k j) ∘ F) :
    ∃ e : X ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ Y, e ∘ p = q ∘ restrictPunctured F hf hi hz := by
  have := simplyConnectedSpace_punctured hd
  have := ChartedSpace.locallyPathConnectedSpace E {x : E // x ≠ 0}
  let f := restrictPunctured F hf hi hz
  have heq (j : I) (v : {x : E // x ≠ 0}) : f (g j • v) = k j • f v := by
    apply Subtype.ext
    rw [← puncturedDeckExtension_apply hq hd]
    change F (g j • v).val = puncturedDeckExtension hq hd (k j) (F v.val)
    rw [← puncturedDeckExtension_apply hp hd]
    exact congrFun (he j) _
  apply exists_diffeomorph_of_same_fibers hp hs
    (fun z ↦ (f.isLocalDiffeomorph z).comp _ _ (hq _)) (hs'.comp f.surjective)
  intro x y
  rw [comp_apply, comp_apply, (isQuotientCoveringMap_deck hc hs).apply_eq_iff_mem_orbit,
    (isQuotientCoveringMap_deck hc' hs').apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨j, rfl⟩ := hg a
    exact ⟨k j, (heq j y).symm.trans (congrArg f ha)⟩
  · rintro ⟨a, ha⟩
    obtain ⟨j, rfl⟩ := hk a
    exact ⟨g j, f.injective ((heq j y).trans ha)⟩

end ComplexGeometry
