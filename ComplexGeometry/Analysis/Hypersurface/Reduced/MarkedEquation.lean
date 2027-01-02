module

import ComplexGeometry.Analysis.Hypersurface.Reduced.GermProducts
import ComplexGeometry.Algebra.Polynomial.MarkedFactors
import ComplexGeometry.Analysis.Hypersurface.Branches.SimpleGerm
public import Mathlib.Analysis.Analytic.Order
public import ComplexGeometry.Algebra.Polynomial.MarkedProduct
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SeveralComplexVariables.AnalyticGerm

/-!
# Local equations selected by their multiplicities

The product associated to each mark has a simple transverse arc avoiding
all other marks arbitrarily close to any center carrying that mark.
-/

@[expose] public section

open Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E J : Type*} [Fintype J]

/-- The product of the local equations with the prescribed exponents. -/
noncomputable def markedEquation (s : J → E → ℂ) (m a : J → ℕ) (w : ℕ × ℕ) (x : E) : ℂ :=
  markedProduct (fun i ↦ s i x) m a w

variable [NormedAddCommGroup E] [NormedSpace ℂ E] {s : J → E → ℂ} {x : E}

theorem analyticAt_markedEquation (ha : ∀ i, AnalyticAt ℂ (s i) x)
    (m a : J → ℕ) (w : ℕ × ℕ) : AnalyticAt ℂ (markedEquation s m a w) x := by
  classical
  let n : J → ℕ := fun i ↦ if (m i, a i) = w then 1 else 0
  convert analyticAt_prod_pow ha n using 1
  funext y
  simp only [markedEquation, markedProduct]
  apply Finset.prod_congr rfl
  intro j hj
  dsimp [n]
  split_ifs <;> simp

theorem germ_markedEquation (ha : ∀ i, AnalyticAt ℂ (s i) x)
    (m a : J → ℕ) (w : ℕ × ℕ) :
    ofAnalyticAt _ (analyticAt_markedEquation ha m a w) =
      markedProduct (fun i ↦ ofAnalyticAt (s i) (ha i)) m a w := by
  classical
  let n : J → ℕ := fun i ↦ if (m i, a i) = w then 1 else 0
  have hfun : markedEquation s m a w = fun y ↦ ∏ i, (s i y) ^ n i := by
    funext y
    simp only [markedEquation, markedProduct]
    apply Finset.prod_congr rfl
    intro j hj
    dsimp [n]
    split_ifs <;> simp
  have hcalc := prod_pow_germ ha n (analyticAt_prod_pow ha n)
  have heq : ofAnalyticAt (markedEquation s m a w) (analyticAt_markedEquation ha m a w) =
      ofAnalyticAt (fun y ↦ ∏ i, (s i y) ^ n i) (analyticAt_prod_pow ha n) := by
    apply ofAnalyticAt_eq_iff.mpr
    rw [hfun]
  rw [heq, hcalc]
  simp only [markedProduct]
  apply Finset.prod_congr rfl
  intro j hj
  dsimp [n]
  split_ifs <;> simp

theorem frequently_simple_markedEquation [FiniteDimensional ℂ E]
    (ha : ∀ i, AnalyticAt ℂ (s i) x)
    (hp : ∀ i, Prime (ofAnalyticAt (s i) (ha i)))
    (hr : Pairwise (fun i j ↦ IsRelPrime (ofAnalyticAt (s i) (ha i))
      (ofAnalyticAt (s j) (ha j)))) (m a : J → ℕ) (i : J) :
    ∃ᶠ y in 𝓝 x, (∀ w, w ≠ (m i, a i) → markedEquation s m a w y ≠ 0) ∧
      ∃ v : E, analyticOrderAt
        (fun z : ℂ ↦ markedEquation s m a (m i, a i) (y + z • v)) 0 = 1 := by
  classical
  have hfreq := frequently_simple_zero_of_family ha hp hr i
  have han : ∀ᶠ y in 𝓝 x, ∀ j, AnalyticAt ℂ (s j) y :=
    Filter.eventually_all.mpr (fun j ↦ (ha j).eventually_analyticAt)
  apply (hfreq.and_eventually han).mono
  intro y hy
  obtain ⟨⟨hy0, hyne, v, hv⟩, hay⟩ := hy
  refine ⟨?_, v, ?_⟩
  · intro w hw
    apply markedProduct_ne_zero w
    intro j hj
    apply hyne j
    intro hji
    subst j
    exact hw hj.symm
  let r : E → ℂ := fun z ↦ ∏ j ∈ Finset.univ.erase i,
    if (m j, a j) = (m i, a i) then s j z else 1
  have hra : AnalyticAt ℂ r y := by
    apply Finset.analyticAt_fun_prod
    intro j hj
    split_ifs
    · exact hay j
    · exact analyticAt_const
  have hrn : r y ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    split_ifs
    · exact hyne j (Finset.mem_erase.mp hj).1
    · exact one_ne_zero
  have hfactor : ∀ z, markedEquation s m a (m i, a i) z = s i z * r z := by
    intro z
    simpa [markedEquation, markedProduct, r] using
      (Finset.mul_prod_erase Finset.univ
        (fun j ↦ if (m j, a j) = (m i, a i) then s j z else 1)
        (Finset.mem_univ i)).symm
  have hfa : AnalyticAt ℂ (fun z : ℂ ↦ s i (y + z • v)) 0 := by
    let L : ℂ →L[ℂ] E := (1 : ℂ →L[ℂ] ℂ).smulRight v
    apply (hay i).comp_of_eq (analyticAt_const.add (L.analyticAt 0))
    simp [L]
  have hrl : AnalyticAt ℂ (fun z : ℂ ↦ r (y + z • v)) 0 := by
    let L : ℂ →L[ℂ] E := (1 : ℂ →L[ℂ] ℂ).smulRight v
    apply hra.comp_of_eq (analyticAt_const.add (L.analyticAt 0))
    simp [L]
  have hrzero : analyticOrderAt (fun z : ℂ ↦ r (y + z • v)) 0 = 0 := by
    apply hrl.analyticOrderAt_eq_zero.mpr
    simpa using hrn
  simp_rw [hfactor]
  rw [analyticOrderAt_fun_mul hfa hrl, hv, hrzero, add_zero]

end ComplexGeometry
