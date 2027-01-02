module

import ComplexGeometry.Curve.Divisor.DivisorClass
public import Mathlib.Algebra.BigOperators.Finprod
public import ComplexGeometry.Curve.Divisor.DivisorLine
public import ComplexGeometry.LineBundle.Picard.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Degree of a divisor on a compact curve

The degree only uses compactness and local finiteness. When all the
point lines have the same class it also determines the class of
every divisor line.
-/

public noncomputable section

open Function Set
open scoped ContDiff Manifold Classical

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] [CompactSpace B]

/-- Sum of local coefficients, including negative coefficients. -/
@[expose] def degree : Function.locallyFinsupp B ℤ →+ ℤ where
  toFun D := ∑ᶠ b, D b
  map_zero' := by
    exact finsum_zero
  map_add' := by
    intro D E
    exact finsum_add_distrib D.finite_support E.finite_support

/-- On a compact space the degree is the finite sum of the coefficients. -/
theorem degree_eq_sum (D : Function.locallyFinsupp B ℤ) :
    degree D = ∑ b ∈ D.finite_support.toFinset, D b := by
  exact finsum_eq_sum _ D.finite_support

theorem degree_single (b : B) (n : ℤ) :
    degree (Function.locallyFinsuppWithin.single b n) = n := by
  change (∑ᶠ x, (Function.locallyFinsuppWithin.single b n) x) = n
  rw [finsum_eq_sum_of_support_subset _ (s := {b}) (by
    intro x hx
    by_contra hxb
    have hx' : x ≠ b := by simpa using hxb
    apply hx
    simp [Function.locallyFinsuppWithin.single_apply, hx'])]
  simp [Function.locallyFinsuppWithin.single_apply]

theorem degree_nonneg {D : Function.locallyFinsupp B ℤ} (hD : 0 ≤ D) : 0 ≤ degree D := by
  rw [degree_eq_sum]
  apply Finset.sum_nonneg
  intro b hb
  exact hD b

variable [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

theorem picardClass_eq_pow_degree {g : PicardGroup ℂ B}
    (h : ∀ b, (line (Function.locallyFinsuppWithin.single b (1 : ℤ))).picardClass = g)
    (D : Function.locallyFinsupp B ℤ) : (line D).picardClass = g ^ degree D := by
  let S := D.finite_support.toFinset
  have hsum : ∀ s : Finset B,
      (line (∑ b ∈ s, Function.locallyFinsuppWithin.single b (D b))).picardClass =
        g ^ (∑ b ∈ s, D b) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      simpa using picardClass_zsmul (0 : Function.locallyFinsupp B ℤ) 0
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, picardClass_add, ih, zpow_add]
      congr 1
      have he : Function.locallyFinsuppWithin.single b (D b) =
          (D b) • Function.locallyFinsuppWithin.single b (1 : ℤ) := by
        ext x
        by_cases hxb : x = b
        · subst x; simp [Function.locallyFinsuppWithin.single_apply]
        · simp [Function.locallyFinsuppWithin.single_apply, hxb]
      rw [he, picardClass_zsmul, h]
  have he := Function.locallyFinsuppWithin.sum_apply_smul_single_eq_self_on_univ D.finite_support
  have hh := hsum S
  rw [he] at hh
  rw [degree_eq_sum]
  exact hh

end ComplexGeometry.CurveDivisor
