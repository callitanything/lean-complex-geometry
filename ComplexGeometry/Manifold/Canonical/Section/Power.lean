module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import ComplexGeometry.Manifold.Canonical.Coordinates.Basic

/-!
# Integral powers of the canonical bundle

A section is stored by its scalar value at each point in the frame of the preferred chart
at that point. The function of these values need not be continuous. Holomorphicity is
required of the coefficients in each *fixed* chart. A negative exponent uses the dual frame.

The transition from the coordinates at `p` to the coefficients at `q` uses the derivative
from the chart at `q` to the one at `p`. In degree one this is precisely the convention
of `CanonicalSection.coeff_change`.
-/

@[expose] public noncomputable section

open Bundle Module Set TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Multiplier for a canonical coefficient when changing charts from `p` to `q`. -/
def transition (p q x : M) : ℂ :=
  LinearMap.det (tangentCoordChange 𝓘(ℂ, E) q p x : E →ₗ[ℂ] E)

/-- Coefficient of a power of the canonical bundle in the chart at `p`. -/
def powerCoeff (m : ℤ) (f : M → ℂ) (p x : M) : ℂ := transition E x p x ^ m * f x

/-- An atlas description of the global holomorphic sections of the integer power `K^m`.
The coefficients in fixed charts contain all regularity conditions. -/
def canonicalPower (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] (m : ℤ) :
    Submodule ℂ (M → ℂ) where
  carrier := {f | ∀ p, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (powerCoeff E m f p) (chartAt E p).source}
  add_mem' := by
    intro f g hf hg p
    apply ((hf p).add (hg p)).congr
    intro x _
    simp [powerCoeff, mul_add]
  zero_mem' := by
    intro p
    have h : powerCoeff E m (0 : M → ℂ) p = fun _ ↦ 0 := by
      ext x
      simp [powerCoeff]
    rw [h]
    exact contMDiffOn_const
  smul_mem' := by
    intro c f hf p
    have h : powerCoeff E m (c • f) p = fun x ↦ c * powerCoeff E m f p x := by
      ext x
      simp only [powerCoeff, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    rw [h]
    exact contMDiffOn_const.mul (hf p)

variable {E} {p q r x : M}

theorem transition_self (hp : x ∈ (chartAt E p).source) : transition E p p x = 1 := by
  have h : (tangentCoordChange 𝓘(ℂ, E) p p x : E →ₗ[ℂ] E) = LinearMap.id := by
    ext v
    exact tangentCoordChange_self (I := 𝓘(ℂ, E)) (v := v) (by simpa using hp)
  rw [transition, h, LinearMap.det_id]

theorem transition_comp (hp : x ∈ (chartAt E p).source)
    (hq : x ∈ (chartAt E q).source) (hr : x ∈ (chartAt E r).source) :
    transition E p r x = transition E q r x * transition E p q x := by
  unfold transition
  rw [mul_comm, ← LinearMap.det_comp]
  congr 1
  ext v
  exact (tangentCoordChange_comp (I := 𝓘(ℂ, E)) (v := v) (w := r) (x := q) (y := p)
    (z := x) (by simp only [extChartAt_source]; exact ⟨⟨hr, hq⟩, hp⟩)).symm

theorem transition_ne_zero (hp : x ∈ (chartAt E p).source) (hq : x ∈ (chartAt E q).source) :
    transition E p q x ≠ 0 := by
  have h := transition_comp hp hq hp
  rw [transition_self hp] at h
  exact right_ne_zero_of_mul_eq_one h.symm

@[simp]
theorem powerCoeff_self (m : ℤ) (f : M → ℂ) (p : M) : powerCoeff E m f p p = f p := by
  rw [powerCoeff, transition_self (mem_chart_source E p), one_zpow, one_mul]

theorem powerCoeff_change (m : ℤ) (f : M → ℂ) (hp : x ∈ (chartAt E p).source)
    (hq : x ∈ (chartAt E q).source) :
    powerCoeff E m f q x = transition E p q x ^ m * powerCoeff E m f p x := by
  rw [powerCoeff, powerCoeff, transition_comp (mem_chart_source E x) hp hq, mul_zpow, mul_assoc]

theorem powerCoeff_eq_zero_iff (m : ℤ) (f : M → ℂ) (hp : x ∈ (chartAt E p).source) :
    powerCoeff E m f p x = 0 ↔ f x = 0 := by
  simp [powerCoeff, zpow_ne_zero m (transition_ne_zero (mem_chart_source E x) hp)]

end ComplexGeometry
