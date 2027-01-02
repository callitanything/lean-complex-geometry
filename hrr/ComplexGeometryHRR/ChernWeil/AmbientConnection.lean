module

public import ComplexGeometryHRR.ChernWeil.ConnectionForm
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The ambient connection of a direct summand

Let `ι` embed a bundle as a direct summand with projection `σ`, and let `p = ι σ`. A connection `∇`
of the bundle gives the connection `d + A` with `A u = ι ∇ (σ u) - (1 - p) dp u` on the product, for
which `p` is parallel.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti AtiyahSinger Bundle Filter
open scoped Bundle Manifold ContDiff Topology

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ, F) ∞ M]
  {E : M → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [TopologicalSpace (TotalSpace G E)]
  [FiberBundle G E] [VectorBundle ℂ G E]
  [VectorBundle ℝ G E] [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable (P : SmoothSummand (F := F) (G := G) E V)

theorem sum_matrixColumn (T : V →ₗ[ℂ] V) :
    ∑ a, matrixColumn a (T (Module.finBasis ℂ V a)) = T.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [sum_apply]
  change _ = T u
  conv_rhs => rw [← (Module.finBasis ℂ V).sum_repr u, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ (map_smul T _ _).symm

/-- The projection of the product onto the summand. -/
def SmoothSummand.projection : C^∞⟮𝓘(ℝ, F), M; 𝓘(ℝ, End V), End V⟯ :=
  ⟨fun x ↦ ((P.incl.toLinear x).comp (P.proj x)).toContinuousLinearMap, by
    have h : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, End V) ∞ fun x ↦ ∑ a, matrixColumn a
        (P.incl.toLinear x (P.proj x (Module.finBasis ℂ V a))) :=
      contMDiff_finsetSum fun a _ ↦ (matrixColumn a).contDiff.contMDiff.comp fun x ↦
        P.incl.smooth _ x (P.smooth_proj _ x)
    exact h.congr fun x ↦ (sum_matrixColumn ((P.incl.toLinear x).comp (P.proj x))).symm⟩

omit [IsManifold 𝓘(ℝ, F) ∞ M] [VectorBundle ℂ G E] [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)]
  [FiniteDimensional ℝ F] [FiniteDimensional ℂ G] [VectorBundle ℝ G E] in
theorem SmoothSummand.projection_apply (x : M) (u : V) :
    P.projection x u = P.incl.toLinear x (P.proj x u) := rfl

omit [IsManifold 𝓘(ℝ, F) ∞ M] [VectorBundle ℂ G E] [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)]
  [FiniteDimensional ℝ F] [FiniteDimensional ℂ G] [VectorBundle ℝ G E] in
theorem SmoothSummand.projection_mul_self (x : M) :
    P.projection x * P.projection x = P.projection x :=
  ContinuousLinearMap.ext fun u ↦ congrArg (P.incl.toLinear x) (P.proj_incl x (P.proj x u))

variable (cov : CovariantDerivative 𝓘(ℝ, F) G E)
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The derivatives of the sections given by the vectors of the ambient space, as a form. -/
def derivativeForm : SmoothForm 𝓘(ℝ, F) M (End V) 1 :=
  columnForm fun a ↦ covariantForm cov P.incl (P.smooth_proj (Module.finBasis ℂ V a))

omit [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)] [FiniteDimensional ℂ G] [VectorBundle ℂ G E] in
theorem derivativeForm_apply (hc : IsComplexLinear cov) (x : M)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, F) x) (u : V) :
    (derivativeForm P cov).val x v u =
      P.incl.toLinear x (ambientDerivative cov P hc x (v 0) u) :=
  columnForm_apply _ x v ((P.incl.toLinear x).comp (ambientDerivative cov P hc x (v 0)))
    (fun _ ↦ rfl) u

/-- The connection on the product defined by a connection of the summand. -/
def ambientConnection : SmoothForm 𝓘(ℝ, F) M (End V) 1 :=
  derivativeForm P cov - mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction P.projection) +
    castForm (Nat.zero_add 1) (mulForm (SmoothForm.ofFunction P.projection)
      (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction P.projection)))

omit [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)] [FiniteDimensional ℂ G] [VectorBundle ℂ G E] in
theorem ambientConnection_apply (x : M)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, F) x) :
    (ambientConnection P cov).val x v = (derivativeForm P cov).val x v -
      (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction P.projection)).val x v +
        P.projection x * (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction P.projection)).val x v := by
  have h : (castForm (Nat.zero_add 1) (mulForm (SmoothForm.ofFunction P.projection)
      (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction P.projection)))).val x v = P.projection x *
        (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction P.projection)).val x v := by
    rw [SmoothForm.cast_apply, mulForm_zero_left_apply]
    exact congrArg (· * _) (congrFun (SmoothForm.ofFunction_apply_zero _) x)
  exact congrArg (fun a : End V ↦ (derivativeForm P cov).val x v -
    (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction P.projection)).val x v + a) h

omit [FiniteDimensional ℂ V] in
/-- The derivative of a function with endomorphism values, applied to a fixed vector. -/
theorem mextDeriv_ofFunction_apply {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (g : C^∞⟮𝓘(ℝ, F), N; 𝓘(ℝ, End V), End V⟯) (x : N) (v : Fin 1 → TangentSpace 𝓘(ℝ, F) x)
    (u : V) : (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction g)).val x v u =
      mvfderiv 𝓘(ℝ, F) (fun y ↦ g y u) x (v 0) := by
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  let L : End V →L[ℝ] V := (ContinuousLinearMap.apply ℂ V u).restrictScalars ℝ
  conv_lhs => rw [hv, mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero]
  exact (mvfderiv_clm L g x (v 0)).symm

omit [FiniteDimensional ℂ G] in
/-- The projection onto the summand is parallel for the ambient connection. -/
theorem isParallel_ambientConnection
    (hc : IsComplexLinear cov) :
    IsParallel (ambientConnection P cov) (ambientConnection P cov)
      (SmoothForm.ofFunction P.projection) := by
  rw [isParallel_iff_apply]
  intro x v
  have hp : (SmoothForm.ofFunction P.projection).val x 0 = P.projection x :=
    congrFun (SmoothForm.ofFunction_apply_zero _) x
  have hD := mextDeriv_idempotent (mulForm_ofFunction P.projection_mul_self) x v
  have hP := P.projection_mul_self x
  have ha : P.projection x * (derivativeForm P cov).val x v = (derivativeForm P cov).val x v := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    change P.projection x ((derivativeForm P cov).val x v u) = _
    rw [derivativeForm_apply P cov hc]
    exact congrArg (P.incl.toLinear x) (P.proj_incl x _)
  have hb : (derivativeForm P cov).val x v = P.projection x *
      (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction P.projection)).val x v +
        (derivativeForm P cov).val x v * P.projection x := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    change _ = P.projection x
      ((mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction P.projection)).val x v u) +
        (derivativeForm P cov).val x v (P.projection x u)
    rw [derivativeForm_apply P cov hc, derivativeForm_apply P cov hc,
      mextDeriv_ofFunction_apply]
    exact (congrArg (P.incl.toLinear x) (cov_eq cov P hc (P.smooth_proj u x) (v 0))).trans
      (map_add _ _ _)
  rw [ambientConnection_apply, hp]
  rw [hp] at hD
  generalize (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction P.projection)).val x v = D at hD hb ⊢
  generalize (derivativeForm P cov).val x v = a at ha hb ⊢
  generalize P.projection x = q at hP hD ha hb ⊢
  have h0 : q * D * q = 0 := by
    have h := congrArg (q * ·) hD
    simp only [mul_add, ← mul_assoc, hP] at h
    exact left_eq_add.mp ((add_comm _ _).trans h.symm |>.symm)
  have h1 : q * (a - D + q * D) - (a - D + q * D) * q = a - a * q + D * q - q * D * q := by
    rw [mul_add, mul_sub, add_mul, sub_mul, ha, ← mul_assoc, hP]
    abel
  rw [h1, h0, sub_zero]
  nth_rewrite 1 [hD]
  nth_rewrite 1 [hb]
  abel

end IndexInterop.ChernWeil
