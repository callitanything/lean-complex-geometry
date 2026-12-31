module

public import ComplexGeometryHRR.ChernWeil.Frame
public import ComplexGeometryHRR.ChernWeil.UniversalLine
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Curvature of a line spanned by a vector

A smooth nowhere vanishing vector function spans a line at every point. In degree two the trace
form of the orthogonal projection is the derivative of `⟨s, ds⟩ / ‖s‖²`. Multiplication of the
vector by a function `f` adds `df / f`.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti ComplexGeometry ComplexGeometry.Singular
open scoped Manifold ContDiff InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The orthogonal projection onto the line of a vector. -/
def lineProjection (s : V) : End V := ((‖s‖ ^ 2)⁻¹ : ℝ) • InnerProductSpace.rankOne ℂ s s

theorem real_smul_eq (r : ℝ) (a : End V) : r • a = (r : ℂ) • a := (Complex.coe_smul r a).symm

theorem isBoundedBilinearMap_rankOne :
    IsBoundedBilinearMap ℝ fun p : V × V ↦ (InnerProductSpace.rankOne ℂ p.1 p.2 : End V) where
  add_left x x' y := by
    rw [map_add]
    rfl
  smul_left r x y := by
    rw [real_smul_eq]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    change ⟪y, w⟫_ℂ • (r • x) = (r : ℂ) • (⟪y, w⟫_ℂ • x)
    rw [← Complex.coe_smul r x, smul_comm]
  add_right x y y' := map_add _ _ _
  smul_right r x y := by
    rw [real_smul_eq]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    change ⟪r • y, w⟫_ℂ • x = (r : ℂ) • (⟪y, w⟫_ℂ • x)
    rw [← Complex.coe_smul r y, inner_smul_left, Complex.conj_ofReal, smul_smul]
  bound := ⟨1, one_pos, fun x y ↦ by simp⟩

theorem contDiff_rankOne {f g : V → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun s ↦ (InnerProductSpace.rankOne ℂ (f s) (g s) : End V) := by
  have h : ContDiff ℝ ∞ fun p : V × V ↦ (InnerProductSpace.rankOne ℂ p.1 p.2 : End V) :=
    isBoundedBilinearMap_rankOne.contDiff
  exact h.comp (hf.prodMk hg)

theorem contDiffAt_inv_norm_sq {s : V} (hs : s ≠ 0) :
    ContDiffAt ℝ ∞ (fun s : V ↦ ((‖s‖ ^ 2)⁻¹ : ℝ)) s :=
  ((contDiff_norm_sq ℂ).contDiffAt).inv (by simpa using hs)

theorem rankOne_mul (x y z w : V) :
    (InnerProductSpace.rankOne ℂ x y : End V) * InnerProductSpace.rankOne ℂ z w =
      ⟪y, z⟫_ℂ • InnerProductSpace.rankOne ℂ x w :=
  InnerProductSpace.rankOne_comp_rankOne x y z w

theorem inv_norm_sq_mul_inner {s : V} (hs : s ≠ 0) :
    (((‖s‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪s, s⟫_ℂ = 1 := by
  have hn : (‖s‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hs
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  exact inv_mul_cancel₀ (pow_ne_zero 2 hn)

theorem lineProjection_mul_self {s : V} (hs : s ≠ 0) :
    lineProjection s * lineProjection s = lineProjection s := by
  rw [lineProjection, real_smul_eq, smul_mul_smul_comm, rankOne_mul, smul_smul, mul_assoc,
    inv_norm_sq_mul_inner hs, mul_one]

theorem lineProjection_smul {s : V} {c : ℂ} (hc : c ≠ 0) :
    lineProjection (c • s) = lineProjection s := by
  have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
  have h : (InnerProductSpace.rankOne ℂ (c • s) (c • s) : End V) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ s s := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    change ⟪c • s, w⟫_ℂ • (c • s) = ((‖c‖ ^ 2 : ℝ) : ℂ) • (⟪s, w⟫_ℂ • s)
    rw [inner_smul_left, smul_smul, smul_smul, mul_right_comm, mul_comm _ c, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [lineProjection, lineProjection, h, real_smul_eq, real_smul_eq, smul_smul, norm_smul]
  congr 1
  push_cast
  rw [mul_pow, mul_inv, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hn), one_mul]

theorem contDiffAt_lineProjection {s : V} (hs : s ≠ 0) :
    ContDiffAt ℝ ∞ (lineProjection (V := V)) s :=
  (contDiffAt_inv_norm_sq hs).smul (contDiff_rankOne contDiff_id contDiff_id).contDiffAt

variable (e : V)

/-- The frame given by a vector function. -/
def vectorFrame (s : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯ :=
  ⟨fun x ↦ InnerProductSpace.rankOne ℂ (s x) e,
    (contDiff_rankOne contDiff_id contDiff_const).contMDiff.comp s.contMDiff⟩

/-- The dual frame. -/
def vectorCoframe (s : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯) (hs : ∀ x, s x ≠ 0) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯ :=
  ⟨fun x ↦ ((‖s x‖ ^ 2)⁻¹ : ℝ) • InnerProductSpace.rankOne ℂ e (s x), fun x ↦
    (((contDiffAt_inv_norm_sq (hs x)).smul (contDiff_rankOne contDiff_const
      contDiff_id).contDiffAt).contMDiffAt).comp x s.contMDiff.contMDiffAt⟩

/-- The projection onto the line. -/
def vectorProjection (s : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯) (hs : ∀ x, s x ≠ 0) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯ :=
  ⟨fun x ↦ lineProjection (s x), fun x ↦
    (contDiffAt_lineProjection (hs x)).contMDiffAt.comp x s.contMDiff.contMDiffAt⟩

variable (s : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯) (hs : ∀ x, s x ≠ 0)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The derivative of the image under a linear map. -/
theorem mvfderiv_clm {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : F →L[ℝ] G) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), F⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ L (f y)) x v = L (mvfderiv 𝓘(ℝ, E) f x v) := by
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x := f.contMDiff.mdifferentiable (by simp) x
  have h := (L.hasMFDerivAt (x := f x)).comp x hf.hasMFDerivAt
  exact DFunLike.congr_fun h.mfderiv v

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The derivative of a product of a complex function and a vector function. -/
theorem mvfderiv_complex_smul (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (t : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ f y • t y) x v =
      f x • mvfderiv 𝓘(ℝ, E) t x v + mvfderiv 𝓘(ℝ, E) f x v • t x := by
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x := f.contMDiff.mdifferentiable (by simp) x
  have ht : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) t x := t.contMDiff.mdifferentiable (by simp) x
  have hp : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × V) (fun y ↦ (f y, t y)) x
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x).prod (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) t x)) :=
    ⟨hf.hasMFDerivAt.1.prodMk ht.hasMFDerivAt.1, hf.hasMFDerivAt.2.prodMk ht.hasMFDerivAt.2⟩
  have hs : HasFDerivAt (fun p : ℂ × V ↦ p.1 • p.2) _ (f x, t x) :=
    (isBoundedBilinearMap_smul (𝕜 := ℝ) (A := ℂ) (E := V)).hasFDerivAt (f x, t x)
  exact DFunLike.congr_fun (hs.hasMFDerivAt.comp x hp).mfderiv v

variable [FiniteDimensional ℂ V]

/-- The trace of the connection matrix of the frame. -/
def vectorPotential : SmoothForm 𝓘(ℝ, E) M ℂ 1 :=
  SmoothForm.mapCoeff ((endTrace V).restrictScalars ℝ) (frameConnection
    (SmoothForm.ofFunction (vectorFrame e s)) (SmoothForm.ofFunction (vectorCoframe e s hs)))

theorem vectorPotential_apply (he : ‖e‖ = 1) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    (vectorPotential e s hs).val x ![v] =
      (((‖s x‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪s x, mvfderiv 𝓘(ℝ, E) s x v⟫_ℂ := by
  let L : V →L[ℝ] End V :=
    ((isBoundedBilinearMap_rankOne (V := V)).isBoundedLinearMap_left e).toContinuousLinearMap
  have hd : (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (vectorFrame e s))).val x ![v] =
      InnerProductSpace.rankOne ℂ (mvfderiv 𝓘(ℝ, E) s x v) e := by
    rw [mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero]
    exact mvfderiv_clm L s x v
  have hc : (SmoothForm.ofFunction (vectorCoframe e s hs)).val x 0 = vectorCoframe e s hs x :=
    congrFun (SmoothForm.ofFunction_apply_zero _) x
  rw [vectorPotential, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, frameConnection_apply,
    hd, hc]
  change endTrace V ((((‖s x‖ ^ 2)⁻¹ : ℝ) • (InnerProductSpace.rankOne ℂ e (s x) : End V)) *
    InnerProductSpace.rankOne ℂ (mvfderiv 𝓘(ℝ, E) s x v) e) = _
  rw [real_smul_eq, smul_mul_assoc, rankOne_mul, map_smul, map_smul, endTrace_apply]
  have ht : LinearMap.trace ℂ V (InnerProductSpace.rankOne ℂ e e : End V) = 1 := by
    refine (InnerProductSpace.trace_rankOne (𝕜 := ℂ) e e).trans ?_
    rw [inner_self_eq_norm_sq_to_K, he]
    norm_num
  rw [ht, smul_eq_mul, smul_eq_mul, mul_one]

/-- The trace form of the projection onto the line is the derivative of the potential. -/
theorem trace_vectorProjection (he : ‖e‖ = 1) :
    (complexTraceForm (endTrace V) (endTrace_mul_comm V) (isParallel_grassmann
      (mulForm_ofFunction (g := vectorProjection s hs) fun x ↦ lineProjection_mul_self (hs x)))
        1).val = mextDerivₗ 𝓘(ℝ, E) 1 (vectorPotential e s hs) := by
  have h1 : ⟪e, e⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he]
    simp
  have hST (x : M) : vectorFrame e s x * vectorCoframe e s hs x = vectorProjection s hs x := by
    change (InnerProductSpace.rankOne ℂ (s x) e : End V) *
      (((‖s x‖ ^ 2)⁻¹ : ℝ) • (InnerProductSpace.rankOne ℂ e (s x) : End V)) = lineProjection (s x)
    rw [mul_smul_comm, rankOne_mul, h1, one_smul, lineProjection]
  have hTS (x : M) : vectorCoframe e s hs x * vectorFrame e s x =
      (InnerProductSpace.rankOne ℂ e e : End V) := by
    change (((‖s x‖ ^ 2)⁻¹ : ℝ) • (InnerProductSpace.rankOne ℂ e (s x) : End V)) *
      InnerProductSpace.rankOne ℂ (s x) e = _
    rw [real_smul_eq, smul_mul_assoc, rankOne_mul, smul_smul, inv_norm_sq_mul_inner (hs x),
      one_smul]
  have hSe (x : M) : (InnerProductSpace.rankOne ℂ (s x) e : End V) *
      InnerProductSpace.rankOne ℂ e e = InnerProductSpace.rankOne ℂ (s x) e := by
    rw [rankOne_mul, h1, one_smul]
  have heT (x : M) : (InnerProductSpace.rankOne ℂ e e : End V) * vectorCoframe e s hs x =
      vectorCoframe e s hs x := by
    change (InnerProductSpace.rankOne ℂ e e : End V) *
      (((‖s x‖ ^ 2)⁻¹ : ℝ) • (InnerProductSpace.rankOne ℂ e (s x) : End V)) = _
    rw [mul_smul_comm, rankOne_mul, h1, one_smul]
    rfl
  refine trace_curvature_eq_mextDeriv ((endTrace V).restrictScalars ℝ) (endTrace_mul_comm V)
    (ofFunction_mul _ _ _ hST) (ofFunction_mul _ _ _ fun x ↦ ?_)
      (ofFunction_mul _ _ _ fun x ↦ ?_) ?_
  · rw [← hST, mul_assoc, hTS]
    exact hSe x
  · rw [← hST, ← mul_assoc, hTS, heT]
  · let c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, End V), End V⟯ :=
      ⟨fun _ ↦ InnerProductSpace.rankOne ℂ e e, contMDiff_const⟩
    rw [ofFunction_mul _ _ c hTS]
    refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    have hv : v = ![v 0] := by
      ext i
      fin_cases i
      rfl
    rw [hv, mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero]
    exact DFunLike.congr_fun (mvfderiv_const (I := 𝓘(ℝ, E)) (M := M) (x := x)
      (InnerProductSpace.rankOne ℂ e e : End V)) (v 0)

/-- Multiplication of the vector by a function adds the logarithmic derivative. -/
theorem vectorPotential_smul (he : ‖e‖ = 1) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) (hf : ∀ x, f x ≠ 0)
    (t : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, V), V⟯) (ht : ∀ x, t x ≠ 0) (h : ∀ x, s x = f x • t x) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (vectorPotential e s hs).val x ![v] = (vectorPotential e t ht).val x ![v] +
      (f x)⁻¹ * mvfderiv 𝓘(ℝ, E) f x v := by
  rw [vectorPotential_apply e s hs he, vectorPotential_apply e t ht he]
  have hd : mvfderiv 𝓘(ℝ, E) s x v = f x • mvfderiv 𝓘(ℝ, E) t x v +
      mvfderiv 𝓘(ℝ, E) f x v • t x := by
    rw [← mvfderiv_complex_smul]
    congr 2
    exact funext h
  have hn := inv_norm_sq_mul_inner (ht x)
  have hc : (f x)⁻¹ * f x = 1 := inv_mul_cancel₀ (hf x)
  have hN : (((‖s x‖ ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (f x)) =
      (((‖t x‖ ^ 2)⁻¹ : ℝ) : ℂ) * (f x)⁻¹ := by
    have h₁ : (‖f x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hf x)
    have h₂ : (‖t x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (ht x)
    have h₃ : f x * starRingEnd ℂ (f x) = (‖f x‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    have h₄ : starRingEnd ℂ (f x) = (‖f x‖ : ℂ) ^ 2 * (f x)⁻¹ := by
      rw [← h₃, mul_right_comm, mul_inv_cancel₀ (hf x), one_mul]
    rw [h, norm_smul, h₄]
    push_cast
    field_simp
  rw [hd, h, inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right, ← h,
    ← mul_assoc, hN]
  linear_combination ((((‖t x‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪t x, mvfderiv 𝓘(ℝ, E) t x v⟫_ℂ) * hc +
    ((f x)⁻¹ * mvfderiv 𝓘(ℝ, E) f x v) * hn

end IndexInterop.ChernWeil
