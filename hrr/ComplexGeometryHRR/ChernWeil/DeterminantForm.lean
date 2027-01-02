module

public import ComplexGeometryHRR.ChernWeil.ConnectionChernClass
public import ComplexGeometryHRR.ChernWeil.EvenForms
public import ComplexGeometryHRR.ChernWeil.MatrixNewton

/-!
# Chern forms and the determinant

In a frame the Chern form `cₖ(∇)` is the part of degree `2k` of `det (1 + i/2π Ω)`. The determinant
is taken over the commutative ring of forms of even degree.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti ComplexGeometry ComplexGeometry.Singular Bundle TopologicalSpace Matrix
open scoped Bundle Manifold ContDiff

section Entries

variable {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ G) {k l : ℕ}

/-- An entry of the matrix of an endomorphism. -/
def matrixEntry (i j : ι) : End G →L[ℝ] ℂ :=
  (LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℂ ℂ i j).comp
    ((LinearMap.toMatrix b b).toLinearMap.comp
      (ContinuousLinearMap.coeLM ℂ : (G →L[ℂ] G) →ₗ[ℂ] G →ₗ[ℂ] G)))).restrictScalars ℝ

theorem matrixEntry_apply (i j : ι) (A : End G) :
    matrixEntry b i j A = LinearMap.toMatrix b b A i j := rfl

theorem matrixEntry_mul (i j : ι) (A B : End G) :
    matrixEntry b i j (A * B) = ∑ m, matrixEntry b i m A * matrixEntry b m j B :=
  congrFun (congrFun (LinearMap.toMatrix_mul b (A : G →ₗ[ℂ] G) (B : G →ₗ[ℂ] G)) i) j

theorem matrixEntry_one (i j : ι) : matrixEntry b i j 1 = (1 : Matrix ι ι ℂ) i j :=
  congrFun (congrFun (LinearMap.toMatrix_one b) i) j

theorem sum_matrixEntry (A : End G) : ∑ i, matrixEntry b i i A = realTrace G A :=
  (LinearMap.trace_eq_matrix_trace ℂ b (A : G →ₗ[ℂ] G)).symm

/-- The entries of a product of forms with endomorphism values. -/
theorem mapCoeff_matrixEntry_mul (i j : ι) (θ : SmoothForm 𝓘(ℝ, F) N (End G) k)
    (η : SmoothForm 𝓘(ℝ, F) N (End G) l) :
    SmoothForm.mapCoeff (matrixEntry b i j) (mulForm θ η) =
      ∑ m, mulForm (SmoothForm.mapCoeff (matrixEntry b i m) θ)
        (SmoothForm.mapCoeff (matrixEntry b m j) η) := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [smoothForm_sum_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply, map_smul, map_sum]
  simp only [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  have h (A B : End G) := matrixEntry_mul b i j A B
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    simp [hs, h, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

/-- A product of complex multiples of two complex-valued forms. -/
theorem mulForm_smul_smul (c d : ℂ) (φ : SmoothForm 𝓘(ℝ, F) N ℂ k)
    (ψ : SmoothForm 𝓘(ℝ, F) N ℂ l) : mulForm (c • φ) (d • ψ) = (c * d) • mulForm φ ψ := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  change _ = (c * d) • (mulForm φ ψ).val x v
  rw [SmoothForm.coe_wedgeWith, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply,
    RoughForm.wedgeWith_apply, smul_comm (c * d)]
  refine congrArg (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹ • ·) ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h (x y : ℂ) : c * x * (d * y) = c * d * (x * y) := by ring
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, one_smul]
    exact h _ _
  · rw [hs, Units.neg_smul, one_smul, Units.neg_smul, one_smul, smul_neg]
    exact congrArg Neg.neg (h _ _)

/-- The matrix with entries `z Ωᵢⱼ` in the ring of even forms. -/
def formMatrix (z : ℂ) (k : ℕ) (θ : SmoothForm 𝓘(ℝ, F) N (End G) (2 * k)) :
    Matrix ι ι (EvenForms N 𝓘(ℝ, F)) :=
  fun i j ↦ evenOf k (z • SmoothForm.mapCoeff (matrixEntry b i j) θ)

/-- The powers of the curvature matrix. -/
theorem formMatrix_pow (z : ℂ) (A : SmoothForm 𝓘(ℝ, F) N (End G) 1) (k : ℕ) :
    formMatrix b z 1 (curvature A) ^ k = formMatrix b (z ^ k) k
      (curvaturePower A (SmoothForm.ofFunction (ContMDiffMap.const 1)) k) := by
  induction k with
  | zero =>
    ext1 i j
    have h : SmoothForm.mapCoeff (matrixEntry b i j)
        (SmoothForm.ofFunction (I := 𝓘(ℝ, F)) (M := N) (ContMDiffMap.const (1 : End G))) =
          (1 : Matrix ι ι ℂ) i j • unitForm := by
      refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
      rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, ofFunction_val]
      refine (matrixEntry_one b i j).trans ?_
      change _ = (1 : Matrix ι ι ℂ) i j • unitForm.val x v
      rw [unitForm, ofFunction_val]
      exact (mul_one _).symm
    rw [pow_zero, pow_zero, formMatrix, one_smul]
    change _ = evenOf 0 (SmoothForm.mapCoeff (matrixEntry b i j)
      (SmoothForm.ofFunction (ContMDiffMap.const 1)))
    rw [h]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, one_smul, evenOf_one]
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, zero_smul, map_zero]
  | succ k ih =>
    rw [pow_succ, ih]
    ext1 i j
    rw [Matrix.mul_apply]
    simp only [formMatrix, evenOf_mul, mulForm_smul_smul, ← pow_succ]
    rw [← map_sum]
    refine congrArg (evenOf (k + 1)) ?_
    change _ = z ^ (k + 1) • SmoothForm.mapCoeff (matrixEntry b i j) (mulForm _ (curvature A))
    rw [mapCoeff_matrixEntry_mul, Finset.smul_sum]
    rfl

/-- The trace of the matrix of a form is the trace of the form. -/
theorem trace_formMatrix (z : ℂ) (k : ℕ) (θ : SmoothForm 𝓘(ℝ, F) N (End G) (2 * k)) :
    (formMatrix b z k θ).trace = evenOf k (z • SmoothForm.mapCoeff (realTrace G) θ) := by
  have h : ∑ i, SmoothForm.mapCoeff (matrixEntry b i i) θ =
      SmoothForm.mapCoeff (realTrace G) θ := by
    refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    rw [smoothForm_sum_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      ← sum_matrixEntry b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  rw [← h, Finset.smul_sum, map_sum]
  rfl

/-- Forms that satisfy Newton's identities with the traces of the powers of the curvature are the
coefficients of the determinant. -/
theorem detCoeff_formMatrix (z : ℂ) (A : SmoothForm 𝓘(ℝ, F) N (End G) 1)
    (c : ∀ k, SmoothForm 𝓘(ℝ, F) N ℂ (2 * k)) (h0 : c 0 = unitForm)
    (hc : ∀ k, (k + 1) • c (k + 1) = ∑ j : Fin (k + 1), (-1 : ℤ) ^ (k - j.1) •
      castForm (by have := j.2; omega) (mulForm (c j.1) (z ^ (k + 1 - j.1) •
        SmoothForm.mapCoeff (realTrace G) (curvaturePower A
          (SmoothForm.ofFunction (ContMDiffMap.const 1)) (k + 1 - j.1))))) (k : ℕ) :
    detCoeff (formMatrix b z 1 (curvature A)) k = evenOf k (c k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [detCoeff_zero, h0, evenOf_one]
    | succ k =>
      have h₁ := succ_mul_detCoeff (formMatrix b z 1 (curvature A)) k
      rw [← Finset.sum_range_reflect, ← Fin.sum_univ_eq_sum_range (fun j ↦
        (-1 : EvenForms N 𝓘(ℝ, F)) ^ (k + 1 - 1 - j) *
          detCoeff (formMatrix b z 1 (curvature A)) (k - (k + 1 - 1 - j)) *
            (formMatrix b z 1 (curvature A) ^ (k + 1 - 1 - j + 1)).trace)] at h₁
      have h₂ := congrArg (evenOf (k + 1)) (hc k)
      rw [map_nsmul, map_sum] at h₂
      have h₃ : (k + 1) • detCoeff (formMatrix b z 1 (curvature A)) (k + 1) =
          (k + 1) • evenOf (k + 1) (c (k + 1)) := by
        refine ((nsmul_eq_mul _ _).trans h₁).trans (Eq.trans ?_ h₂.symm)
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := j.2
        have e₁ : k - (k + 1 - 1 - j.1) = j.1 := by omega
        have e₂ : k + 1 - 1 - j.1 + 1 = k + 1 - j.1 := by omega
        rw [e₁, e₂, ih j.1 hj, formMatrix_pow, trace_formMatrix, map_zsmul]
        rw [mul_assoc, evenOf_mul,
          ← evenOf_cast (show j.1 + (k + 1 - j.1) = k + 1 by omega) (by omega), castForm_castForm,
          Nat.add_sub_cancel]
        rcases Nat.even_or_odd (k - j.1) with hp | hp
        · rw [hp.neg_one_pow, hp.neg_one_pow, one_mul, one_zsmul]
        · rw [hp.neg_one_pow, hp.neg_one_pow, neg_one_mul, neg_one_zsmul]
      exact evenForms_nsmul_injective (Nat.succ_ne_zero k) h₃

/-- The part of degree `2k` of the determinant is its `k`-th coefficient. -/
theorem evenPart_det {M : Matrix ι ι (EvenForms N 𝓘(ℝ, F))}
    {c : ∀ k, SmoothForm 𝓘(ℝ, F) N ℂ (2 * k)} (h : ∀ k, detCoeff M k = evenOf k (c k)) (k : ℕ) :
    evenPart k (1 + M).det = c k := by
  rw [det_one_add_eq_sum, map_sum]
  by_cases hk : k ∈ Finset.range ((oneAddMatrix M).det.natDegree + 1)
  · rw [Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun h ↦ (h hk).elim), h, evenPart_evenOf_same]
    rw [h, evenPart_evenOf_ne hj.symm]
  · have h0 : c k = 0 := evenOf_injective k (by
      rw [← h, detCoeff_eq_zero M (by simpa using hk), map_zero])
    rw [h0]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [h, evenPart_evenOf_ne (by rintro rfl; exact hk hj)]

end Entries

section Connection

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]
  [CompactSpace M] {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace G E)] [FiberBundle G E] [VectorBundle ℂ G E] [VectorBundle ℝ G E]
  [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)] (cov : CovariantDerivative 𝓘(ℝ, F) G E)
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (hc : IsComplexLinear cov)
  (e : Trivialization G (π G E)) [MemTrivializationAtlas e]
  {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ G)

/-- **The Chern form and the determinant.** For a smooth complex linear connection over a compact
Hausdorff manifold, `cₖ(∇)` is in every frame the part of degree `2k` of `det (1 + i/2π Ω)`, where
`Ω` is the matrix of curvature forms in a basis of the model fiber. -/
theorem det_curvature_eq_connectionChernForm (k : ℕ) :
    evenPart k (1 + formMatrix b (Complex.I / (2 * Real.pi)) 1
      (curvature (frameConnectionForm cov e))).det =
      SmoothForm.mpullback (frameInclusion (F := F) e) (frameInclusion (F := F) e).contMDiff
        (connectionChernForm cov hc k).val := by
  let j := frameInclusion (F := F) e
  refine evenPart_det (c := fun k ↦ SmoothForm.mpullback j j.contMDiff
    (connectionChernForm cov hc k).val) (detCoeff_formMatrix b _ _ _ ?_ fun k ↦ ?_) k
  · rw [connectionChernForm_zero]
    exact pullback_ofFunction j (ContMDiffMap.const 1)
  · let Φ : complexClosedForms F M (2 * (k + 1)) →+
        SmoothForm 𝓘(ℝ, F) (frameDomain e) ℂ (2 * (k + 1)) :=
      (SmoothForm.mpullback j j.contMDiff).toAddMonoidHom.comp
        (complexClosedForms F M (2 * (k + 1))).subtype.toAddMonoidHom
    have h := congrArg Φ (newtonForm_succ (connectionPowerForm cov hc) k)
    rw [map_nsmul, map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ (map_zsmul Φ _ _).trans ?_)
    refine congrArg (fun φ ↦ (-1 : ℤ) ^ (k - i.1) • φ) ?_
    refine (congrArg (SmoothForm.mpullback j j.contMDiff) (castClosed_val _ _)).trans ?_
    refine (pullback_castForm j.contMDiff _ _).trans (congrArg (castForm _) ?_)
    refine (pullback_mulForm j.contMDiff _ _).trans ?_
    exact congrArg (mulForm _) (isPowerForm_connectionPowerForm cov hc (k + 1 - i.1) e)

end Connection

end IndexInterop.ChernWeil
