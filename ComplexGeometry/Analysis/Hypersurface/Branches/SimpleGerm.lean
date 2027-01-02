module

import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedGerm
import ComplexGeometry.Analysis.Hypersurface.Reduced.GermSeparation
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SeveralComplexVariables.AnalyticGerm

/-!
# Simple slices avoiding other components

An analytic hypersurface with prime germ has smooth points outside any
relatively prime local equation, arbitrarily close to the original point.
The witnessing slice is a straight line through the smooth point.
-/

public section

open Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f g : E → ℂ}

theorem frequently_simple_zero_and_ne_zero (hf : AnalyticAt ℂ f x)
    (hp : Prime (ofAnalyticAt f hf)) (hg : AnalyticAt ℂ g x)
    (hr : IsRelPrime (ofAnalyticAt f hf) (ofAnalyticAt g hg)) :
    ∃ᶠ y in 𝓝 x, f y = 0 ∧ g y ≠ 0 ∧
      ∃ v : E, analyticOrderAt (fun z : ℂ ↦ f (y + z • v)) 0 = 1 := by
  have hzero : f x = 0 := by
    by_contra h
    apply hp.not_isUnit
    apply (SeveralComplexVariables.AnalyticGerm.isUnit_iff _).mpr
    simpa using h
  obtain ⟨v, hd, hrel⟩ := exists_direction_isRelPrime hf hp
  let d : E → ℂ := fun y ↦ fderiv ℂ f y v
  have hprod : IsRelPrime (ofAnalyticAt f hf) (ofAnalyticAt (g * d) (hg.mul hd)) := by
    rw [ofAnalyticAt_mul g d hg hd]
    apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hh
    rcases hp.dvd_mul.mp hh with h | h
    · exact (hp.irreducible.isRelPrime_iff_not_dvd.mp hr) h
    · exact (hp.irreducible.isRelPrime_iff_not_dvd.mp hrel) h
  have hfreq := frequently_zero_and_ne_zero hf (hg.mul hd) hzero hprod
  apply (hfreq.and_eventually hf.eventually_analyticAt).mono
  intro y h
  obtain ⟨⟨hyf, hne⟩, hy⟩ := h
  have hgy : g y ≠ 0 := by
    intro hz
    apply hne
    simp [hz]
  have hdy : fderiv ℂ f y v ≠ 0 := by
    intro hz
    apply hne
    simp [hz]
  refine ⟨hyf, hgy, v, ?_⟩
  let L : ℂ →L[ℂ] E := (1 : ℂ →L[ℂ] ℂ).smulRight v
  have hline : AnalyticAt ℂ (fun z : ℂ ↦ f (y + z • v)) 0 := by
    apply hy.comp_of_eq (analyticAt_const.add (L.analyticAt 0))
    simp [L]
  apply hline.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · simpa using hyf
  · have hy' : HasFDerivAt f (fderiv ℂ f y) (y + L 0) := by
      simpa using hy.differentiableAt.hasFDerivAt
    have hh := hy'.comp_hasDerivAt 0 (L.hasDerivAt.const_add y)
    simpa [L] using (show deriv (fun z : ℂ ↦ f (y + L z)) 0 ≠ 0 by
      change deriv (f ∘ fun z : ℂ ↦ y + L z) 0 ≠ 0
      rw [hh.deriv]
      simpa [L] using hdy)

theorem frequently_simple_zero_of_family {J : Type*} [Fintype J] {s : J → E → ℂ}
    (ha : ∀ i, AnalyticAt ℂ (s i) x)
    (hp : ∀ i, Prime (ofAnalyticAt (s i) (ha i)))
    (hr : Pairwise (fun i j ↦ IsRelPrime (ofAnalyticAt (s i) (ha i))
      (ofAnalyticAt (s j) (ha j)))) (i : J) :
    ∃ᶠ y in 𝓝 x, s i y = 0 ∧ (∀ j, j ≠ i → s j y ≠ 0) ∧
      ∃ v : E, analyticOrderAt (fun z : ℂ ↦ s i (y + z • v)) 0 = 1 := by
  classical
  let t : Finset J := Finset.univ.erase i
  have hrel : ∀ (u : Finset J) (hu : ∀ j ∈ u, j ≠ i),
      IsRelPrime (ofAnalyticAt (s i) (ha i))
        (ofAnalyticAt (∏ j ∈ u, s j) (u.analyticAt_prod (fun j _ ↦ ha j))) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro hu
      simp only [Finset.prod_empty]
      change IsRelPrime (ofAnalyticAt (s i) (ha i)) 1
      exact isRelPrime_one_right
    | @insert j u hju ih =>
      intro hu
      have hj : j ≠ i := hu j (Finset.mem_insert_self j u)
      have hu' : ∀ k ∈ u, k ≠ i := fun k hk ↦ hu k (Finset.mem_insert_of_mem hk)
      have hnotj := (hp i).irreducible.isRelPrime_iff_not_dvd.mp (hr hj.symm)
      have hnotu := (hp i).irreducible.isRelPrime_iff_not_dvd.mp (ih hu')
      have heq : ofAnalyticAt (∏ k ∈ insert j u, s k)
          ((insert j u).analyticAt_prod (fun k _ ↦ ha k)) =
          ofAnalyticAt (s j) (ha j) *
            ofAnalyticAt (∏ k ∈ u, s k) (u.analyticAt_prod (fun k _ ↦ ha k)) := by
        rw [← ofAnalyticAt_mul]
        apply ofAnalyticAt_eq_iff.mpr
        filter_upwards with z
        simp [Finset.prod_insert hju]
      rw [heq]
      apply (hp i).irreducible.isRelPrime_iff_not_dvd.mpr
      intro h
      rcases (hp i).dvd_mul.mp h with h | h
      · exact hnotj h
      · exact hnotu h
  have ht : ∀ j ∈ t, j ≠ i := by
    intro j hj
    exact (Finset.mem_erase.mp hj).1
  have hfreq := frequently_simple_zero_and_ne_zero (ha i) (hp i)
    (t.analyticAt_prod (fun j _ ↦ ha j)) (hrel t ht)
  apply hfreq.mono
  intro y hy
  obtain ⟨hy0, hyn, v, hv⟩ := hy
  refine ⟨hy0, ?_, v, hv⟩
  intro j hji
  have hj : j ∈ t := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  intro hz
  apply hyn
  have hzprod : (∏ j ∈ t, s j y) = 0 := Finset.prod_eq_zero hj hz
  simpa only [Finset.prod_apply] using hzprod

end ComplexGeometry
