module

public import ComplexGeometryHRR.ChernWeil.Idempotent

/-!
# Trace forms in a local frame

Let `S` and `T` be functions with `S T = p` and `T S = q`, where `q` is constant. The columns of `S`
are a frame of the image of `p`. The connection matrix in this frame is `T dS`, and the trace forms
of `p` are those of this matrix. In degree two the trace form is the derivative of the trace of
the connection matrix.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- The connection matrix `T dS` of a frame. -/
def frameConnection (S T : SmoothForm I M B 0) : SmoothForm I M B 1 :=
  castForm (Nat.zero_add 1) (mulForm T (mextDerivₗ I 0 S))

theorem frameConnection_apply (S T : SmoothForm I M B 0) (x : M) (v : Fin 1 → TangentSpace I x) :
    (frameConnection S T).val x v = T.val x 0 * (mextDerivₗ I 0 S).val x v := by
  rw [frameConnection, SmoothForm.cast_apply, mulForm_zero_left_apply]
  rfl

/-- The frame is parallel. -/
theorem isParallel_frame {p S T : SmoothForm I M B 0} (hST : mulForm S T = p)
    (hS : mulForm p S = S) : IsParallel (grassmannConnection p) (frameConnection S T) S := by
  rw [isParallel_iff_apply]
  intro x v
  rw [frameConnection_apply, grassmannConnection_apply]
  have h₁ : S.val x 0 * T.val x 0 = p.val x 0 := by rw [← mulForm_zero_apply, hST]
  have h₂ : p.val x 0 * S.val x 0 = S.val x 0 := by rw [← mulForm_zero_apply, hS]
  have h₃ : p.val x 0 * p.val x 0 = p.val x 0 := by
    conv_lhs => rw [← h₁, ← mul_assoc, h₁, h₂]
    exact h₁
  have h₄ := mextDeriv_mul_zero p S x v
  rw [hS] at h₄
  generalize (mextDerivₗ I 0 p).val x v = D at h₄ ⊢
  generalize (mextDerivₗ I 0 S).val x v = d at h₄ ⊢
  generalize p.val x 0 = P at *
  generalize S.val x 0 = s at *
  have h₅ : D * s = d - P * d := eq_sub_of_add_eq h₄.symm
  rw [← mul_assoc, h₁, sub_mul, smul_mul_assoc, mul_assoc, h₅, mul_sub, ← mul_assoc, h₃, sub_self,
    smul_zero, zero_sub, neg_sub, sub_sub_cancel]

/-- The trace form of degree two in a frame. -/
theorem trace_curvature_eq_mextDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (τ : B →L[ℝ] F) (hτ : ∀ a b, τ (a * b) = τ (b * a)) {p S T : SmoothForm I M B 0}
    (hST : mulForm S T = p) (hS : mulForm p S = S) (hT : mulForm T p = T)
    (hq : mextDerivₗ I 0 (mulForm T S) = 0) :
    SmoothForm.mapCoeff τ (curvaturePower (grassmannConnection p) p 1) =
      mextDerivₗ I 1 (SmoothForm.mapCoeff τ (frameConnection S T)) := by
  have h := trace_curvaturePower_eq τ hτ (isParallel_frame hST hS) T 1
  rw [hST] at h
  refine h.trans ?_
  let A := frameConnection S T
  have hA : mulForm (mulForm T S) A = castForm (Nat.zero_add 1).symm A := by
    apply Subtype.ext
    ext x v
    rw [mulForm_zero_left_apply, SmoothForm.cast_apply, frameConnection_apply, mulForm_zero_apply]
    have h₁ : T.val x 0 * S.val x 0 * T.val x 0 = T.val x 0 := by
      rw [mul_assoc, ← mulForm_zero_apply S, hST, ← mulForm_zero_apply, hT]
    rw [← mul_assoc, h₁]
  have hd : castForm (Nat.zero_add 2) (mulForm (mulForm T S) (mextDerivₗ I 1 A)) =
      mextDerivₗ I 1 A := by
    have h' := mextDeriv_mulForm_even Even.zero (mulForm T S) A
    rw [hA, mextDeriv_castForm, hq, map_zero, LinearMap.zero_apply, map_zero] at h'
    have h₂ := congrArg (castForm (I := I) (M := M) (F := B) (rfl : 0 + 1 + 1 = 2))
      (h'.trans (zero_add _))
    rw [castForm_castForm, castForm_castForm] at h₂
    exact h₂.symm
  have hAA : castForm (Nat.zero_add 2) (mulForm (mulForm T S) (mulForm A A)) = mulForm A A := by
    have h' := mulForm_assoc (mulForm T S) A A
    rw [hA, mulForm_cast_left] at h'
    have h₂ := congrArg (castForm (I := I) (M := M) (F := B) (rfl : 0 + 1 + 1 = 2)) h'
    rw [castForm_castForm, castForm_castForm] at h₂
    exact h₂.symm
  have hF : castForm (Nat.zero_add 2) (mulForm (mulForm T S) (curvature A)) = curvature A := by
    rw [curvature, map_add, map_add]
    exact congrArg₂ (· + ·) hd hAA
  have hp : curvaturePower A (mulForm T S) 1 = mulForm (mulForm T S) (curvature A) := rfl
  rw [← trace_curvature τ hτ]
  exact congrArg (SmoothForm.mapCoeff τ) hF

end IndexInterop.ChernWeil
