module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Holomorphic coordinates on a single fiber

A parametrization of the entire fiber is holomorphic and has an inverse
which is holomorphic at every point of the fiber in the ambient manifold.
Two such parametrizations differ by a biholomorphism of the typical fiber.
-/

@[expose] public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E W : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {Y B F : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
  [TopologicalSpace F] [ChartedSpace W F]

def IsHolomorphicFiberCoordinate (f : Y → B) (b : B) (e : F → Y) : Prop :=
  ContMDiff 𝓘(ℂ, W) 𝓘(ℂ, E) ∞ e ∧ (∀ w, f (e w) = b) ∧
  ∃ k : Y → F, LeftInverse k e ∧ ∀ y, f y = b →
    e (k y) = y ∧ ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, W) ∞ k y

namespace IsHolomorphicFiberCoordinate

variable {E W} {f : Y → B} {b : B} {e e' : F → Y}

theorem injective (h : IsHolomorphicFiberCoordinate E W f b e) : Injective e :=
  h.2.2.choose_spec.1.injective

theorem exists_preimage (h : IsHolomorphicFiberCoordinate E W f b e)
    {y : Y} (hy : f y = b) : ∃ w, e w = y :=
  ⟨_, (h.2.2.choose_spec.2 y hy).1⟩

theorem reparametrize (h : IsHolomorphicFiberCoordinate E W f b e)
    (a : F ≃ₘ⟮𝓘(ℂ, W), 𝓘(ℂ, W)⟯ F) :
    IsHolomorphicFiberCoordinate E W f b (e ∘ a) := by
  obtain ⟨he, hf, k, hk, h'⟩ := h
  refine ⟨he.comp a.contMDiff, fun _ ↦ hf _, a.symm ∘ k, ?_, ?_⟩
  · exact fun w ↦ by simp only [comp_apply, hk _, a.symm_apply_apply]
  · intro y hy
    exact ⟨by simp only [comp_apply, a.apply_symm_apply, (h' y hy).1],
      a.symm.contMDiff.contMDiffAt.comp _ (h' y hy).2⟩

theorem exists_change (h : IsHolomorphicFiberCoordinate E W f b e)
    (h' : IsHolomorphicFiberCoordinate E W f b e') :
    ∃ a : F ≃ₘ⟮𝓘(ℂ, W), 𝓘(ℂ, W)⟯ F, e = e' ∘ a := by
  obtain ⟨he, hf, k, hk, hu⟩ := h
  obtain ⟨he', hf', k', hk', hu'⟩ := h'
  let a : F ≃ₘ⟮𝓘(ℂ, W), 𝓘(ℂ, W)⟯ F :=
    { toFun := k' ∘ e
      invFun := k ∘ e'
      left_inv := fun x ↦ by simp only [comp_apply, (hu' _ (hf x)).1, hk x]
      right_inv := fun x ↦ by simp only [comp_apply, (hu _ (hf' x)).1, hk' x]
      contMDiff_toFun := fun x ↦ (hu' _ (hf x)).2.comp _ (he x)
      contMDiff_invFun := fun x ↦ (hu _ (hf' x)).2.comp _ (he' x) }
  exact ⟨a, funext fun x ↦ (hu' _ (hf x)).1.symm⟩

end IsHolomorphicFiberCoordinate

end ComplexGeometry
