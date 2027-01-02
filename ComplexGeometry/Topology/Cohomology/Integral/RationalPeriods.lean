module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomology
public import ComplexGeometry.Topology.Cohomology.Rational.RationalComparison

/-!
# Rational periods of integral classes

A family of classes with diagonal periods detects independence on the
homology side. If the tested cycles span rational homology, the same
data express every rational cohomology class in the chosen family.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ComplexGeometry.Singular

open ANNS.AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- Extend integral singular classes to rational chains and rational values. -/
def withRationalCoefficients (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingularCohomology X ℤ n →ₗ[ℤ] RationalCohomology X n :=
  (rationalCohomologyEquiv X n).symm.toLinearMap.comp (rationalize X n)

theorem withRationalCoefficients_pullback (f : C(X, Y)) (a : SingularCohomology Y ℤ n) :
    withRationalCoefficients X n (singularPullback ℤ f n a) =
      TopCat.singularCohomologyMap (TopCat.ofHom f) n (withRationalCoefficients Y n a) := by
  change (rationalCohomologyEquiv X n).symm (rationalize X n (singularPullback ℤ f n a)) = _
  rw [rationalize_pullback, rationalCohomologyEquiv_symm_pullback]
  rfl

theorem withRationalCoefficients_eval (a : SingularCohomology X ℤ n)
    (u : IntegralHomology X n) :
    (TopCat.singularCohomologyDualEquiv (TopCat.of X) (k := ℚ) n
        (withRationalCoefficients X n a)) (IntegralHomology.toRational X n u) =
      (evalSingular X ℤ n a u : ℚ) := by
  have h := eval_rationalCohomologyEquiv ((rationalCohomologyEquiv X n).symm
    (rationalize X n a)) u
  rw [LinearEquiv.apply_symm_apply, eval_rationalize, ← TopCat.singularCohomologyDualEquiv_apply] at h
  exact h.symm

variable {ι : Type*} (a : ι → SingularCohomology X ℤ n) (u : ι → IntegralHomology X n)
  (hn : ∀ i, evalSingular X ℤ n (a i) (u i) ≠ 0)
  (hz : ∀ i j, i ≠ j → evalSingular X ℤ n (a i) (u j) = 0)

include hn hz

theorem linearIndependent_of_diagonal_periods :
    LinearIndependent ℚ (fun i ↦ IntegralHomology.toRational X n (u i)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro S g h i hi
  let D := TopCat.singularCohomologyDualEquiv (TopCat.of X) (k := ℚ) n
  have hEval (j : ι) : D (withRationalCoefficients X n (a i))
      (IntegralHomology.toRational X n (u j)) = (evalSingular X ℤ n (a i) (u j) : ℚ) :=
    withRationalCoefficients_eval (a i) (u j)
  have hsum := congrArg (D (withRationalCoefficients X n (a i))) h
  simp only [map_sum, map_smul, smul_eq_mul, map_zero, hEval] at hsum
  have he : (∑ j ∈ S, g j * (evalSingular X ℤ n (a i) (u j) : ℚ)) =
      g i * (evalSingular X ℤ n (a i) (u i) : ℚ) := by
    apply Finset.sum_eq_single i
    · intro j hj hji
      rw [hz i j (Ne.symm hji)]
      simp
    · intro hnot
      exact (hnot hi).elim
  rw [he] at hsum
  have hn': (evalSingular X ℤ n (a i) (u i) : ℚ) ≠ 0 := by exact_mod_cast hn i
  exact (mul_eq_zero.mp hsum).resolve_right hn'

theorem expansion_of_diagonal_periods [Fintype ι]
    (hu : Submodule.span ℚ (Set.range fun i ↦ IntegralHomology.toRational X n (u i)) = ⊤)
    (x : RationalCohomology X n) :
    x = ∑ i, ((TopCat.singularCohomologyDualEquiv (TopCat.of X) (k := ℚ) n x)
              (IntegralHomology.toRational X n (u i)) / (evalSingular X ℤ n (a i) (u i) : ℚ)) •
            withRationalCoefficients X n (a i) := by
  classical
  let D := TopCat.singularCohomologyDualEquiv (TopCat.of X) (k := ℚ) n
  apply D.injective
  apply LinearMap.ext_on_range hu
  intro j
  have hEval (i : ι) : D (withRationalCoefficients X n (a i))
      (IntegralHomology.toRational X n (u j)) = (evalSingular X ℤ n (a i) (u j) : ℚ) :=
    withRationalCoefficients_eval (a i) (u j)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hEval]
  change D x (IntegralHomology.toRational X n (u j)) = ∑ i,
    (D x (IntegralHomology.toRational X n (u i)) /
      (evalSingular X ℤ n (a i) (u i) : ℚ)) * (evalSingular X ℤ n (a i) (u j) : ℚ)
  have he : (∑ i, (D x (IntegralHomology.toRational X n (u i)) /
      (evalSingular X ℤ n (a i) (u i) : ℚ)) *
      (evalSingular X ℤ n (a i) (u j) : ℚ)) =
      (D x (IntegralHomology.toRational X n (u j)) /
      (evalSingular X ℤ n (a j) (u j) : ℚ)) *
      (evalSingular X ℤ n (a j) (u j) : ℚ) := by
    apply Finset.sum_eq_single j
    · intro i hi hij
      rw [hz i j hij]
      simp
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [he]
  have hn': (evalSingular X ℤ n (a j) (u j) : ℚ) ≠ 0 := by exact_mod_cast hn j
  exact (div_mul_cancel₀ _ hn').symm

end ComplexGeometry.Singular
