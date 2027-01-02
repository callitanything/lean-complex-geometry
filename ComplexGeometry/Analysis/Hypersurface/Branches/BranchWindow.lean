module

import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedGerm
import ComplexGeometry.Analysis.Hypersurface.Reduced.GermSeparation
import ComplexGeometry.Analysis.Hypersurface.Reduced.GermProducts
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SeveralComplexVariables.AnalyticGerm

/-!
# Dense simple points on a chosen local branch

The complement of the auxiliary equation is dense along the chosen
branch near every sufficiently close point, including branch crossings.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f g : E → ℂ}

theorem frequently_ne_zero_along_zeros (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hr : IsRelPrime (ofAnalyticAt f hf) (ofAnalyticAt g hg)) :
    ∀ᶠ y in 𝓝 x, f y = 0 → ∃ᶠ z in 𝓝 y, f z = 0 ∧ g z ≠ 0 := by
  filter_upwards [eventually_isRelPrime_ofAnalyticAt hf hg hr] with y hy hzero
  obtain ⟨hfy, hgy, hrel⟩ := hy
  exact frequently_zero_and_ne_zero hfy hgy hzero hrel

variable {J : Type*} [Fintype J] {s : J → E → ℂ}

/-- A single auxiliary equation excludes the other branches and the
critical points of this equation in a fixed direction. -/
theorem exists_simple_branch_window
    (ha : ∀ i, AnalyticAt ℂ (s i) x)
    (hp : ∀ i, Prime (ofAnalyticAt (s i) (ha i)))
    (hr : Pairwise (fun i j ↦ IsRelPrime (ofAnalyticAt (s i) (ha i))
      (ofAnalyticAt (s j) (ha j)))) (i : J) :
    ∃ (u : E → ℂ) (hu : AnalyticAt ℂ u x),
      IsRelPrime (ofAnalyticAt (s i) (ha i)) (ofAnalyticAt u hu) ∧
      ∀ᶠ y in 𝓝 x, u y ≠ 0 →
        (∀ j, j ≠ i → s j y ≠ 0) ∧ fderiv ℂ (s i) y ≠ 0 := by
  classical
  obtain ⟨v, hv, hvr⟩ := exists_direction_isRelPrime (ha i) (hp i)
  let d : E → ℂ := fun y ↦ fderiv ℂ (s i) y v
  let m : J → ℕ := fun j ↦ if j = i then 0 else 1
  let q : E → ℂ := fun y ↦ ∏ j, (s j y) ^ m j
  have hq : AnalyticAt ℂ q x := analyticAt_prod_pow ha m
  have hrelq : IsRelPrime (ofAnalyticAt (s i) (ha i)) (ofAnalyticAt q hq) := by
    rw [prod_pow_germ ha m hq]
    apply IsRelPrime.prod_right
    intro j hj
    by_cases hji : j = i
    · simp only [m, hji, ite_true, pow_zero]
      exact isRelPrime_one_right
    · simpa [m, hji] using hr (Ne.symm hji)
  refine ⟨q * d, hq.mul hv, ?_, ?_⟩
  · rw [ofAnalyticAt_mul q d hq hv]
    exact hrelq.mul_right hvr
  · filter_upwards [] with y hy
    have hqne : q y ≠ 0 := left_ne_zero_of_mul hy
    have hdne : d y ≠ 0 := right_ne_zero_of_mul hy
    refine ⟨?_, ?_⟩
    · intro j hji hj
      apply hqne
      change (∏ k, (s k y) ^ m k) = 0
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [m, hji, hj]
    · intro hfzero
      apply hdne
      simp [d, hfzero]

end ComplexGeometry
