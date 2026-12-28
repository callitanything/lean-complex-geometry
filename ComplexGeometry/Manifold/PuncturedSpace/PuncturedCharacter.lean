module

public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedAutomorphism
public import ComplexGeometry.Analysis.PuncturedSpace.Hopf
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The character at the puncture

Extending the deck action gives a holomorphic action on the entire
vector space fixing zero. The determinant of the derivative at zero is
a complex character of the covering group.
-/

@[expose] public noncomputable section

open Function Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  {p : {x : E // x ≠ 0} → Y} (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p)
  (hd : 2 ≤ finrank ℂ E)

/-- The action extended across the missing point. -/
def puncturedDeckExtension : deck p →* (E ≃ₜ E) where
  toFun g := (exists_extension_punctured_deck hp hd g).choose
  map_one' := by
    apply Homeomorph.ext
    intro x
    obtain ⟨_, _, h₀, he⟩ := (exists_extension_punctured_deck hp hd (1 : deck p)).choose_spec
    rw [Homeomorph.one_apply]
    by_cases hx : x = 0
    · exact hx.symm ▸ h₀
    · simpa only [one_smul] using he ⟨x, hx⟩
  map_mul' g k := by
    apply Homeomorph.ext
    intro x
    obtain ⟨_, _, h₀, he⟩ := (exists_extension_punctured_deck hp hd (g * k)).choose_spec
    obtain ⟨_, _, hg₀, hg⟩ := (exists_extension_punctured_deck hp hd g).choose_spec
    obtain ⟨_, _, hk₀, hk⟩ := (exists_extension_punctured_deck hp hd k).choose_spec
    rw [Homeomorph.mul_apply]
    by_cases hx : x = 0
    · rw [hx, h₀, hk₀, hg₀]
    · let v : {x : E // x ≠ 0} := ⟨x, hx⟩
      exact (he v).trans (by rw [mul_smul, ← hg, ← hk])

theorem puncturedDeckExtension_differentiable (g : deck p) :
    Differentiable ℂ (puncturedDeckExtension hp hd g) :=
  (exists_extension_punctured_deck hp hd g).choose_spec.1

@[simp] theorem puncturedDeckExtension_zero (g : deck p) :
    puncturedDeckExtension hp hd g 0 = 0 :=
  (exists_extension_punctured_deck hp hd g).choose_spec.2.2.1

@[simp] theorem puncturedDeckExtension_apply (g : deck p) (x : {x : E // x ≠ 0}) :
    puncturedDeckExtension hp hd g x.val = (g • x).val :=
  (exists_extension_punctured_deck hp hd g).choose_spec.2.2.2 x

/-- Determinant at the puncture. -/
def puncturedDeckCharacter : deck p →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g ↦ jacobian (puncturedDeckExtension hp hd g) 0
      map_one' := by rw [map_one]; exact jacobian_id 0
      map_mul' := fun g k ↦ by
        rw [map_mul]
        change jacobian (puncturedDeckExtension hp hd g ∘ puncturedDeckExtension hp hd k) 0 = _
        rw [jacobian_comp (puncturedDeckExtension_differentiable hp hd g _)
          (puncturedDeckExtension_differentiable hp hd k _), puncturedDeckExtension_zero] }

theorem puncturedDeckCharacter_apply (g : deck p) :
    (puncturedDeckCharacter hp hd g : ℂ) = jacobian (puncturedDeckExtension hp hd g) 0 := rfl

/-- The real character obtained from the logarithm of the modulus. -/
def puncturedDeckLog : deck p →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (Real.log ‖(puncturedDeckCharacter hp hd g : ℂ)‖)
  map_one' := by simp
  map_mul' g k := by
    rw [map_mul, Units.val_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (Units.ne_zero _))
        (norm_ne_zero_iff.mpr (Units.ne_zero _))]
    rfl

theorem puncturedDeckLog_apply (g : deck p) :
    (puncturedDeckLog hp hd g).toAdd = Real.log ‖jacobian (puncturedDeckExtension hp hd g) 0‖ :=
  rfl

end ComplexGeometry
