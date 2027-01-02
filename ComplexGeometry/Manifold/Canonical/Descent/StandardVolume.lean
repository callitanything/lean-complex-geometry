module

import ComplexGeometry.Manifold.Quotient.DeckDescent
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer
import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
import ComplexGeometry.Manifold.Canonical.Section.PowerOperations

/-!
# Canonical powers on quotients of complex vector spaces

A quotient by maps of Jacobian one inherits the standard volume form.
A self-map with a lift of constant Jacobian acts on this form by that constant.
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem transition_model (x y z : E) : transition E x y z = 1 :=
  transition_self (mem_chart_source E z)

theorem mem_canonicalPower_model_iff {m : ℤ} {u : E → ℂ} :
    u ∈ canonicalPower E E m ↔ ContDiff ℂ ∞ u := by
  have h (p : E) : powerCoeff E m u p = u := by
    ext x
    rw [powerCoeff, transition_model, one_zpow, one_mul]
  rw [mem_canonicalPower_iff, ← contMDiff_iff_contDiff]
  constructor
  · intro hu
    have ht := hu 0
    rw [h] at ht
    exact contMDiffOn_univ.mp ht
  · intro hu p
    rw [h]
    exact hu.contMDiffOn

theorem powerPullback_model_apply (g : E → E) (m : ℤ) (w : E → ℂ) (x : E) :
    powerPullback E g m w x = jacobian g x ^ m * w (g x) := rfl

variable {p : E → Y} (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p) (hs : Surjective p)

include hp hs

theorem exists_standard_volume [FiniteDimensional ℂ E]
    {G : Type*} (A : G → E → E) (ha : ∀ g, ContDiff ℂ ∞ (A g))
    (hpa : ∀ g, p ∘ A g = p) (ht : ∀ x y, p x = p y → ∃ g, A g x = y)
    (hj : ∀ g x, jacobian (A g) x = 1) :
    ∃ w : Y → ℂ, w ∈ canonicalPower E Y 1 ∧ (∀ y, w y ≠ 0) ∧
      powerPullback E p 1 w = 1 := by
  have hw : (1 : E → ℂ) ∈ canonicalPower E E 1 :=
    mem_canonicalPower_model_iff.mpr contDiff_const
  have hi : ∀ g, powerPullback E (A g) 1 1 = 1 := by
    intro g
    funext x
    rw [powerPullback_model_apply, hj, one_zpow, one_mul]
    rfl
  obtain ⟨w, ⟨hw', hw''⟩, _⟩ := (exists_power_descent_iff_invariant hp hs A
    (fun g ↦ contMDiff_iff_contDiff.mpr (ha g)) hpa ht hw).mpr hi
  refine ⟨w, hw', ?_, hw''⟩
  intro y
  obtain ⟨x, rfl⟩ := hs y
  intro hz
  have he := congrFun hw'' x
  simp [powerPullback, hz] at he

theorem powerPullback_standard_volume {w : Y → ℂ} (hw : powerPullback E p 1 w = 1)
    {f : Y → Y} {g : E → E} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f)
    (hg : ContDiff ℂ ∞ g) (hl : f ∘ p = p ∘ g)
    {c : ℂ} (hc : ∀ x, jacobian g x = c) :
    powerPullback E f 1 w = c • w := by
  apply powerPullback_injective hp hs 1
  rw [← powerPullback_comp hp.contMDiff hf, hl,
    powerPullback_comp (contMDiff_iff_contDiff.mpr hg) hp.contMDiff, hw]
  funext x
  rw [powerPullback_model_apply, hc, zpow_one, Pi.one_apply, mul_one]
  have he := congrFun hw x
  simp only [powerPullback, Pi.one_apply] at he
  simp only [powerPullback, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, he, mul_one]

end ComplexGeometry
