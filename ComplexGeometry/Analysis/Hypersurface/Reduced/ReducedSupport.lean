module

import ComplexGeometry.Analysis.Hypersurface.Reduced.GermSupport
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SeveralComplexVariables.AnalyticGerm
import SeveralComplexVariables.AnalyticGerm.Factorization

/-!
# Uniqueness of reduced local equations

Every prime divisor of a reduced equation divides an analytic germ
vanishing on its support. A simple zero gives a prime germ.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f g : E → ℂ}

/-- An analytic function vanishing on a reduced hypersurface germ belongs
to the principal ideal of its defining equation. -/
theorem dvd_germ_of_squarefree (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hs : Squarefree (ofAnalyticAt f hf))
    (hz : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0) :
    ofAnalyticAt f hf ∣ ofAnalyticAt g hg := by
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hs.ne_zero).mpr
  intro p hp
  by_cases hd : p ∣ ofAnalyticAt f hf
  · have hpg : p ∣ ofAnalyticAt g hg := prime_dvd_germ_of_support hg hf hz hp hd
    calc
      emultiplicity p (ofAnalyticAt f hf) ≤ 1 :=
        ((squarefree_iff_emultiplicity_le_one _).mp hs p).resolve_right hp.not_isUnit
      _ ≤ emultiplicity p (ofAnalyticAt g hg) := by
        simpa using (le_emultiplicity_of_pow_dvd (k := 1) (by simpa using hpg))
  · rw [emultiplicity_eq_zero.mpr hd]
    exact zero_le

theorem associated_germ_of_same_zeros (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hs : Squarefree (ofAnalyticAt f hf)) (ht : Squarefree (ofAnalyticAt g hg))
    (hz : ∀ᶠ y in 𝓝 x, f y = 0 ↔ g y = 0) :
    Associated (ofAnalyticAt f hf) (ofAnalyticAt g hg) := by
  apply associated_of_dvd_dvd
  · apply dvd_germ_of_squarefree hf hg hs
    filter_upwards [hz] with y hy
    exact hy.mp
  · apply dvd_germ_of_squarefree hg hf ht
    filter_upwards [hz] with y hy
    exact hy.mpr

theorem prime_germ_of_fderiv_ne_zero (hf : AnalyticAt ℂ f x) (hz : f x = 0)
    (hn : fderiv ℂ f x ≠ 0) : Prime (ofAnalyticAt f hf) := by
  apply Irreducible.prime
  rw [irreducible_iff]
  constructor
  · intro hunit
    have hne := (SeveralComplexVariables.AnalyticGerm.isUnit_iff _).mp hunit
    apply hne
    simpa using hz
  · intro a b hab
    by_contra h
    push Not at h
    obtain ⟨p, hp, rfl⟩ := exists_rep a
    obtain ⟨q, hq, rfl⟩ := exists_rep b
    have hp0 : p x = 0 := by
      by_contra hne
      apply h.1
      apply (SeveralComplexVariables.AnalyticGerm.isUnit_iff _).mpr
      simpa using hne
    have hq0 : q x = 0 := by
      by_contra hne
      apply h.2
      apply (SeveralComplexVariables.AnalyticGerm.isUnit_iff _).mpr
      simpa using hne
    have he : f =ᶠ[𝓝 x] p * q := by
      apply (ofAnalyticAt_eq_iff (hf := hf) (hg := hp.mul hq)).mp
      rw [ofAnalyticAt_mul p q hp hq]
      exact hab
    apply hn
    rw [he.fderiv_eq, fderiv_mul hp.differentiableAt hq.differentiableAt, hp0, hq0]
    ext v
    simp

end ComplexGeometry
