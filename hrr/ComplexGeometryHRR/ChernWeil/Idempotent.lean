module

public import ComplexGeometryHRR.ChernWeil.TraceForm

/-!
# Connections defined by idempotents

An idempotent `p` is parallel for the connection `2p dp - dp`, and the members of a complete
orthogonal family are parallel for `∑ pᵢ dpᵢ`.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti
open scoped Manifold ContDiff

section Grassmann

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {k : ℕ}

/-- The connection `2p dp - dp` defined by an idempotent. -/
def grassmannConnection (p : SmoothForm I M B 0) : SmoothForm I M B 1 :=
  2 • castForm (Nat.zero_add 1) (mulForm p (mextDerivₗ I 0 p)) - mextDerivₗ I 0 p

theorem grassmannConnection_apply (p : SmoothForm I M B 0) (x : M)
    (v : Fin 1 → TangentSpace I x) : (grassmannConnection p).val x v =
      2 • (p.val x 0 * (mextDerivₗ I 0 p).val x v) - (mextDerivₗ I 0 p).val x v := by
  have h : (castForm (Nat.zero_add 1) (mulForm p (mextDerivₗ I 0 p))).val x v =
      p.val x 0 * (mextDerivₗ I 0 p).val x v := by
    rw [SmoothForm.cast_apply, mulForm_zero_left_apply]
    rfl
  exact congrArg₂ (fun a b ↦ 2 • a - b) h rfl

/-- The derivative of an idempotent. -/
theorem mextDeriv_idempotent {p : SmoothForm I M B 0} (hp : mulForm p p = p) (x : M)
    (v : Fin 1 → TangentSpace I x) : (mextDerivₗ I 0 p).val x v =
      (mextDerivₗ I 0 p).val x v * p.val x 0 + p.val x 0 * (mextDerivₗ I 0 p).val x v := by
  have h := mextDeriv_mulForm_even Even.zero p p
  have h' : mextDerivₗ I 0 p = castForm (by omega) (mulForm (mextDerivₗ I 0 p) p) +
      castForm (by omega) (mulForm p (mextDerivₗ I 0 p)) := (congrArg _ hp).symm.trans h
  have ha (a b : SmoothForm I M B 1) : (a + b).val x v = a.val x v + b.val x v := rfl
  refine (congrArg (fun a : SmoothForm I M B 1 ↦ a.val x v) h').trans
    ((ha _ _).trans (congrArg₂ (fun a b : B ↦ a + b) ?_ ?_))
  · exact mulForm_zero_right_apply p (mextDerivₗ I 0 p) x v
  · refine (SmoothForm.cast_apply _ _ x v).trans ((mulForm_zero_left_apply _ _ x _).trans ?_)
    rfl

theorem isParallel_grassmann {p : SmoothForm I M B 0} (hp : mulForm p p = p) :
    IsParallel (grassmannConnection p) (grassmannConnection p) p := by
  apply Subtype.ext
  ext x v
  have hP : p.val x 0 * p.val x 0 = p.val x 0 := by
    have h := mulForm_zero_right_apply p p x 0
    rw [hp] at h
    exact h.symm
  have hD := mextDeriv_idempotent hp x v
  have h₁ : (mulForm p (grassmannConnection p)).val x (v ∘ Fin.cast (Nat.zero_add 1)) =
      p.val x 0 * (grassmannConnection p).val x v := mulForm_zero_left_apply _ _ x _
  have h₂ : (castForm (Nat.add_comm 1 0) (mulForm (grassmannConnection p) p)).val x
      (v ∘ Fin.cast (Nat.zero_add 1)) = (grassmannConnection p).val x v * p.val x 0 :=
    (SmoothForm.cast_apply _ _ x _).trans (mulForm_zero_right_apply _ _ x _)
  refine Eq.trans ?_ (congrArg₂ (· - ·) h₁ h₂).symm
  rw [grassmannConnection_apply]
  generalize (mextDerivₗ I 0 p).val x v = D at hD ⊢
  generalize p.val x 0 = P at hP hD ⊢
  have h0 : P * D * P = 0 := by
    have h := congrArg (P * ·) hD
    simp only [mul_add, ← mul_assoc, hP] at h
    exact left_eq_add.mp ((add_comm _ _).trans h.symm |>.symm)
  have : P * (2 • (P * D) - D) - (2 • (P * D) - D) * P = D * P + P * D := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hP, h0]
    abel
  exact hD.trans this.symm

theorem pullback_grassmann {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 2 N] {f : N → M} (hf : ContMDiff J I ∞ f) (p : SmoothForm I M B 0) :
    SmoothForm.mpullback f hf (grassmannConnection p) =
      grassmannConnection (SmoothForm.mpullback f hf p) := by
  rw [grassmannConnection, map_sub, map_nsmul, pullback_castForm, pullback_mulForm,
    ← SmoothForm.mextDerivₗ_mpullback, grassmannConnection]

/-- The connection defined by a finite family of idempotents. -/
def familyConnection {ι : Type*} [Fintype ι] (p : ι → SmoothForm I M B 0) : SmoothForm I M B 1 :=
  ∑ i, castForm (Nat.zero_add 1) (mulForm (p i) (mextDerivₗ I 0 (p i)))

theorem smoothForm_sum_apply {ι : Type*} (s : Finset ι) (φ : ι → SmoothForm I M B k) (x : M)
    (v : Fin k → TangentSpace I x) : (∑ i ∈ s, φ i).val x v = ∑ i ∈ s, (φ i).val x v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

/-- The equation of a parallel function at each tangent vector. -/
theorem isParallel_iff_apply {A A' : SmoothForm I M B 1} {p : SmoothForm I M B 0} :
    IsParallel A A' p ↔ ∀ x v, (mextDerivₗ I 0 p).val x v =
      p.val x 0 * A'.val x v - A.val x v * p.val x 0 := by
  have h₁ (x : M) (v : Fin 1 → TangentSpace I x) :
      (mulForm p A').val x (v ∘ Fin.cast (Nat.zero_add 1)) = p.val x 0 * A'.val x v :=
    mulForm_zero_left_apply _ _ x _
  have h₂ (x : M) (v : Fin 1 → TangentSpace I x) :
      (castForm (Nat.add_comm 1 0) (mulForm A p)).val x (v ∘ Fin.cast (Nat.zero_add 1)) =
        A.val x v * p.val x 0 :=
    (SmoothForm.cast_apply _ _ x _).trans (mulForm_zero_right_apply _ _ x _)
  have h₃ (x : M) (v : Fin 1 → TangentSpace I x) :
      (mulForm p A' - castForm (Nat.add_comm 1 0) (mulForm A p)).val x
        (v ∘ Fin.cast (Nat.zero_add 1)) = p.val x 0 * A'.val x v - A.val x v * p.val x 0 :=
    congrArg₂ (fun a b : B ↦ a - b) (h₁ x v) (h₂ x v)
  constructor
  · intro h x v
    rw [← h₃, ← h]
    rfl
  · intro h
    apply Subtype.ext
    ext x v
    exact (h x v).trans (h₃ x v).symm

/-- The value of a product of functions. -/
theorem mulForm_zero_apply (p q : SmoothForm I M B 0) (x : M) :
    (mulForm p q).val x 0 = p.val x 0 * q.val x 0 := mulForm_zero_right_apply q p x 0

/-- The derivative of a product of functions. -/
theorem mextDeriv_mul_zero (p q : SmoothForm I M B 0) (x : M) (v : Fin 1 → TangentSpace I x) :
    (mextDerivₗ I 0 (mulForm p q)).val x v =
      (mextDerivₗ I 0 p).val x v * q.val x 0 + p.val x 0 * (mextDerivₗ I 0 q).val x v := by
  have h : mextDerivₗ I 0 (mulForm p q) = _ := mextDeriv_mulForm_even Even.zero p q
  have ha (a b : SmoothForm I M B 1) : (a + b).val x v = a.val x v + b.val x v := rfl
  refine (congrArg (fun a : SmoothForm I M B 1 ↦ a.val x v) h).trans
    ((ha _ _).trans (congrArg₂ (fun a b : B ↦ a + b) ?_ ?_))
  · exact mulForm_zero_right_apply q (mextDerivₗ I 0 p) x v
  · refine (SmoothForm.cast_apply _ _ x v).trans ((mulForm_zero_left_apply _ _ x _).trans ?_)
    rfl

/-- The idempotents of a complete orthogonal family are parallel for its connection. -/
theorem isParallel_family {ι : Type*} [Fintype ι] {p : ι → SmoothForm I M B 0}
    (hp : ∀ i, mulForm (p i) (p i) = p i) (ho : ∀ i j, i ≠ j → mulForm (p i) (p j) = 0)
    (h1 : ∀ x, ∑ i, (p i).val x 0 = 1) (j : ι) :
    IsParallel (familyConnection p) (familyConnection p) (p j) := by
  classical
  rw [isParallel_iff_apply]
  intro x v
  let P (i : ι) := (p i).val x 0
  let D (i : ι) := (mextDerivₗ I 0 (p i)).val x v
  have hA : (familyConnection p).val x v = ∑ i, P i * D i := by
    rw [familyConnection, smoothForm_sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SmoothForm.cast_apply, mulForm_zero_left_apply]
    rfl
  have hP (i : ι) : P i * P i = P i := by rw [← mulForm_zero_apply, hp]
  have hPo (i k : ι) (h : i ≠ k) : P i * P k = 0 := by
    rw [← mulForm_zero_apply, ho i k h]
    rfl
  have hD (i : ι) : D i = D i * P i + P i * D i := mextDeriv_idempotent (hp i) x v
  have hDo (i k : ι) (h : i ≠ k) : D i * P k + P i * D k = 0 := by
    rw [← mextDeriv_mul_zero, ho i k h, map_zero]
    rfl
  have hl : P j * ∑ i, P i * D i = P j * D j := by
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [← mul_assoc, hP]
    · intro i _ hi
      rw [← mul_assoc, hPo j i hi.symm, zero_mul]
    · simp
  have hr (i : ι) : P i * D i * P j = if i = j then 0 else -(P i * D j) := by
    split_ifs with h
    · subst h
      have h2 := congrArg (P i * ·) (hD i)
      simp only [mul_add, ← mul_assoc, hP] at h2
      exact left_eq_add.mp (h2.trans (add_comm _ _))
    · rw [mul_assoc, eq_neg_of_add_eq_zero_left (hDo i j h), mul_neg, ← mul_assoc, hP]
  have hs : (∑ i, P i * D i) * P j = P j * D j - D j := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ ↦ hr i]
    have h2 : ∑ i, P i * D j = D j := by rw [← Finset.sum_mul, h1, one_mul]
    have h3 : ∑ i, (if i = j then (0 : B) else -(P i * D j)) =
        ∑ i, ((if i = j then P i * D j else 0) - P i * D j) :=
      Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [h3, Finset.sum_sub_distrib, h2, Finset.sum_ite_eq' Finset.univ j]
    simp
  change D j = P j * _ - _ * P j
  rw [hA, hl, hs, sub_sub_cancel]

theorem curvaturePower_sum {ι : Type*} (s : Finset ι) (A : SmoothForm I M B 1)
    (p : ι → SmoothForm I M B 0) (k : ℕ) :
    curvaturePower A (∑ i ∈ s, p i) k = ∑ i ∈ s, curvaturePower A (p i) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change mulForm (curvaturePower A _ k) _ = ∑ i ∈ s, mulForm (curvaturePower A (p i) k) _
    rw [ih, map_sum, LinearMap.sum_apply]

end Grassmann

end IndexInterop.ChernWeil
