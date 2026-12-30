module

public import AtiyahSinger.Analysis.CoordinateOperator

@[expose] public section

noncomputable section
open AtiyahSinger ContinuousLinearMap
open scoped ContDiff

namespace IndexInterop

variable {n r q : ℕ}
local notation "R" => EuclideanSpace ℝ (Fin n)
local notation "S" => EuclideanSpace ℂ (Fin r)
local notation "T" => EuclideanSpace ℂ (Fin q)

/-- Complex linear map specified by columns. This also permits an empty domain basis. -/
def columns (b : Fin r → T) : S →L[ℂ] T :=
  ∑ a, StrongDual.smulRightL ℂ S T (PiLp.proj 2 (fun _ : Fin r ↦ ℂ) a) (b a)

theorem columns_apply (b : Fin r → T) (w : S) :
    columns b w = ∑ a, w a • b a := by
  unfold columns
  rw [sum_apply]
  rfl

variable {U : Set (EuclideanSpace ℝ (Fin n))}

theorem smooth_columns (b : Fin r → R → T) (hb : ∀ a, ContDiffOn ℝ ∞ (b a) U) :
    ContDiffOn ℝ ∞ (fun z ↦ columns (fun a ↦ b a z)) U := by
  unfold columns
  refine ContDiffOn.sum fun a _ ↦ ?_
  exact ((StrongDual.smulRightL ℂ S T (PiLp.proj 2 (fun _ : Fin r ↦ ℂ) a)).restrictScalars ℝ
    ).contDiff.comp_contDiffOn (hb a)

/-- In the convention using minus i times the derivative, the first coefficient is iA. -/
def coordinateFirst (B : R → S →L[ℂ] T) (A : Fin n → R → S →L[ℂ] T)
    (hB : ContDiffOn ℝ ∞ B U) (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) :
    CoordinateDifferentialOperator n r q 1 U where
  coefficient := Fin.cases (fun _ ↦ B)
    (fun j α z ↦ Complex.I • A (α ⟨0, Nat.zero_lt_succ j.val⟩) z)
  smooth_coefficient k := by
    refine Fin.cases (fun _ ↦ hB) (fun j α ↦ ?_) k
    exact (hA (α ⟨0, Nat.zero_lt_succ j.val⟩)).const_smul Complex.I

theorem coordinateFirst_apply (B : R → S →L[ℂ] T) (A : Fin n → R → S →L[ℂ] T)
    (hB : ContDiffOn ℝ ∞ B U) (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (u : R → S) (z : R) :
    (coordinateFirst B A hB hA).apply u z =
      B z (u z) + ∑ j, A j z (fderiv ℝ u z (EuclideanSpace.single j 1)) := by
  unfold CoordinateDifferentialOperator.apply
  rw [Fin.sum_univ_two, show (1 : Fin 2) = (0 : Fin 1).succ from rfl]
  simp only [coordinateFirst, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ,
    zero_add, pow_zero, pow_one, one_smul, iteratedFDeriv_zero_apply, Fintype.sum_unique,
    smul_apply, map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg]
  change B z (u z) + (∑ α : Fin 1 → Fin n,
    A (α 0) z (iteratedFDeriv ℝ 1 u z (fun t ↦ EuclideanSpace.single (α t) 1))) = _
  simp only [iteratedFDeriv_one_apply]
  exact congrArg (B z (u z) + ·) ((Equiv.funUnique (Fin 1) (Fin n)).sum_comp
    (fun j ↦ A j z (fderiv ℝ u z (EuclideanSpace.single j 1))))

theorem expression_from_columns
    (b : Fin r → R → T) (a : Fin n → Fin r → R → T)
    (hb : ∀ k, ContDiffOn ℝ ∞ (b k) U) (ha : ∀ j k, ContDiffOn ℝ ∞ (a j k) U) :
    ∃ Q : CoordinateDifferentialOperator n r q 1 U, ∀ (u : R → S) (z : R),
      Q.apply u z = (∑ k, u z k • b k z) +
        ∑ j, ∑ k, fderiv ℝ u z (EuclideanSpace.single j 1) k • a j k z := by
  refine ⟨coordinateFirst _ _ (smooth_columns b hb) (fun j ↦ smooth_columns (a j) (ha j)), ?_⟩
  intro u z
  simp only [coordinateFirst_apply, columns_apply]


end IndexInterop
