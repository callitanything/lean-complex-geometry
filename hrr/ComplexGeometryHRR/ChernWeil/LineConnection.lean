module

public import ComplexGeometryHRR.ChernWeil.ConnectionChernClass
public import ComplexGeometry.LineBundle.Curvature.Closedness
public import ComplexGeometry.LineBundle.Bundle
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
public import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
public import ComplexGeometry.LineBundle.Curvature.Logarithm
public import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
public import ComplexGeometry.Surface.Period.Potential.SmoothExtension

/-!
# The Chern connection of a holomorphic line bundle with a metric

Let `L` be a holomorphic line bundle with the metric `e^{uᵢ} |sᵢ|`, where `sᵢ` is the coordinate of
a vector in the `i`-th frame. Its Chern connection is `d + 2 ∂uᵢ` in this frame. The curvature `Ω`
of the connection satisfies `i Ω = -2i ∂∂̄uᵢ`, which is the curvature form of the metric.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti ComplexGeometry ComplexGeometry.Singular Bundle Filter TopologicalSpace
open ComplexGeometry.SurfaceAnalysis.Potentials ComplexGeometry.SurfaceAnalysis.Curvature
open ComplexGeometry.SurfaceAnalysis.Pointwise
open scoped Bundle Manifold ContDiff Topology TauCeti.ComplexManifold

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] (L : LineCocycle E M ι)

/-- The norm of the preferred coordinate on a fiber of a line bundle. -/
scoped instance lineFiberNormed (x : M) : NormedAddCommGroup (L.bundleCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

/-- A fiber of a line bundle as a normed complex vector space. -/
scoped instance lineFiberNormedSpace (x : M) : NormedSpace ℂ (L.bundleCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ ℂ)

/-- A holomorphic line bundle as a real vector bundle. -/
scoped instance lineVectorBundleReal : VectorBundle ℝ ℂ L.bundleCore.Fiber :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L.bundleCore.Fiber

/-- The transition functions of a holomorphic line bundle are smooth over the real numbers. -/
scoped instance lineSmoothBundleReal : ContMDiffVectorBundle ∞ ℂ L.bundleCore.Fiber 𝓘(ℝ, E) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle ∞ ℂ L.bundleCore.Fiber 𝓘(ℂ, E))

variable {L} (a : Weight L)

/-- The connection form `2 ∂u` of a frame, with values `du(v) - i du(iv)`. -/
def lineForm (i : ι) (x : M) : E →L[ℝ] ℂ :=
  let du : E →L[ℝ] ℝ := mvfderiv 𝓘(ℝ, E) (a.u i) x
  Complex.ofRealCLM ∘L du - Complex.I • (Complex.ofRealCLM ∘L du ∘L
    ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem lineForm_apply (i : ι) (x : M) (v : E) :
    lineForm a i x v = (mvfderiv 𝓘(ℝ, E) (a.u i) x v : ℂ) -
      Complex.I * (mvfderiv 𝓘(ℝ, E) (a.u i) x (Complex.I • v : E) : ℂ) := rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The connection form is complex linear. Hence the `(0,1)`-part of the connection is `∂̄`. -/
theorem lineForm_I_smul (i : ι) (x : M) (v : E) :
    lineForm a i x (Complex.I • v) = Complex.I * lineForm a i x v := by
  let du : E →L[ℝ] ℝ := mvfderiv 𝓘(ℝ, E) (a.u i) x
  have h : du (Complex.I • Complex.I • v) = -du v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  change (du (Complex.I • v) : ℂ) - Complex.I * (du (Complex.I • Complex.I • v) : ℂ) =
    Complex.I * ((du v : ℂ) - Complex.I * (du (Complex.I • v) : ℂ))
  rw [h, Complex.ofReal_neg]
  linear_combination (du (Complex.I • v) : ℂ) * Complex.I_mul_I

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The connection is compatible with the metric: the real part of the connection form is the
derivative of the logarithm of the norm of the frame. -/
theorem lineForm_re (i : ι) (x : M) (v : E) :
    (lineForm a i x v).re = mvfderiv 𝓘(ℝ, E) (a.u i) x v := by
  rw [lineForm_apply]
  simp

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The derivative of a product of complex functions. -/
theorem mvfderiv_mul_complex {f g : M → ℂ} {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g x) (v : E) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ f y * g y) x v =
      f x * mvfderiv 𝓘(ℝ, E) g x v + mvfderiv 𝓘(ℝ, E) f x v * g x := by
  have hp : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ × ℂ) (fun y ↦ (f y, g y)) x
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x).prod (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g x)) :=
    ⟨hf.hasMFDerivAt.1.prodMk hg.hasMFDerivAt.1, hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  have hs : HasFDerivAt (fun p : ℂ × ℂ ↦ p.1 * p.2) _ (f x, g x) :=
    (isBoundedBilinearMap_mul (𝕜 := ℝ) (A := ℂ)).hasFDerivAt (f x, g x)
  have H := HasMFDerivAt.comp x (g := fun p : ℂ × ℂ ↦ p.1 * p.2) hs.hasMFDerivAt hp
  exact DFunLike.congr_fun H.mfderiv v

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The connection forms of two frames differ by the logarithmic derivative of the factor. -/
theorem lineForm_change {i j : ι} {x : M} (hi : x ∈ L.domain i) (hj : x ∈ L.domain j)
    (v : E) : L.factor i j x * lineForm a i x v =
      mvfderiv 𝓘(ℝ, E) (L.factor i j) x v + L.factor i j x * lineForm a j x v := by
  have hd := ((L.domain i).isOpen.eventually_mem hi).and ((L.domain j).isOpen.eventually_mem hj)
  have hh := factor_smooth L hi hj
  have h0 := L.factor_ne_zero hi hj
  obtain ⟨z, hz⟩ := branch (hd.mono fun y hy ↦ contMDiffAt_real (factor_smooth L hy.1 hy.2)) h0
  have hzd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) z x :=
    hz.self_of_nhds.1.mdifferentiableAt (by simp)
  have hjd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (a.u j) x :=
    (a.smooth j x hj).mdifferentiableAt (by simp)
  -- the derivative of the factor
  have hg (w : E) : mvfderiv 𝓘(ℝ, E) (L.factor i j) x w =
      L.factor i j x * mvfderiv 𝓘(ℝ, E) z x w := by
    have he : L.factor i j =ᶠ[𝓝 x] fun y ↦ Complex.exp (z y) := hz.mono fun y hy ↦ hy.2.symm
    have hc := HasMFDerivAt.comp x
      (((Complex.hasDerivAt_exp (z x)).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt)
        hzd.hasMFDerivAt
    have h := DFunLike.congr_fun (he.mfderiv_eq.trans hc.mfderiv) w
    refine h.trans ?_
    change mvfderiv 𝓘(ℝ, E) z x w * Complex.exp (z x) = _
    rw [hz.self_of_nhds.2, mul_comm]
  have hI (w : E) : mvfderiv 𝓘(ℝ, E) (L.factor i j) x (Complex.I • w : E) =
      Complex.I * mvfderiv 𝓘(ℝ, E) (L.factor i j) x w := by
    have h₁ := mfderiv_real_apply hh (Complex.I • w)
    have h₂ := mfderiv_real_apply hh w
    exact (h₁.trans (map_smul (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (L.factor i j) x) Complex.I
      w)).trans (congrArg (Complex.I * ·) h₂).symm
  have hzI (w : E) : mvfderiv 𝓘(ℝ, E) z x (Complex.I • w : E) =
      Complex.I * mvfderiv 𝓘(ℝ, E) z x w := by
    have h := hI w
    rw [hg, hg, mul_left_comm] at h
    exact mul_left_cancel₀ h0 h
  -- the derivative of the weight
  have hu (w : E) : mvfderiv 𝓘(ℝ, E) (a.u i) x w =
      mvfderiv 𝓘(ℝ, E) (a.u j) x w + (mvfderiv 𝓘(ℝ, E) z x w).re := by
    have he : a.u i =ᶠ[𝓝 x] fun y ↦ a.u j y + (z y).re := by
      filter_upwards [hd, hz] with y hy hy'
      rw [a.glue i j y hy.1 hy.2, ← hy'.2, Complex.norm_exp, Real.log_exp]
    have hr := HasMFDerivAt.comp x (g := Complex.reCLM)
      (Complex.reCLM.hasFDerivAt.hasMFDerivAt) hzd.hasMFDerivAt
    exact DFunLike.congr_fun (he.mfderiv_eq.trans (hjd.hasMFDerivAt.add hr).mfderiv) w
  rw [lineForm_apply, lineForm_apply, hu, hu, hzI, hg]
  generalize mvfderiv 𝓘(ℝ, E) z x v = b
  have hb : ((b.re : ℝ) : ℂ) - Complex.I * (((Complex.I * b).re : ℝ) : ℂ) = b := by
    apply Complex.ext <;> simp
  push_cast
  linear_combination L.factor i j x * hb

/-- The derivative of a section for the Chern connection of the metric. -/
def chernDerivative (σ : M → ℂ) (x : M) : E →L[ℝ] ℂ :=
  let ds : E →L[ℝ] ℂ := mvfderiv 𝓘(ℝ, E) (L.coeff σ (L.indexAt x)) x
  ds + (lineForm a (L.indexAt x) x).smulRight (σ x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem chernDerivative_apply (σ : M → ℂ) (x : M) (v : E) :
    chernDerivative a σ x v = mvfderiv 𝓘(ℝ, E) (L.coeff σ (L.indexAt x)) x v +
      lineForm a (L.indexAt x) x v * σ x := rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The coordinates of a differentiable section are differentiable. -/
theorem mdifferentiableAt_coeff {σ : M → ℂ} {x : M} {i : ι}
    (hi : x ∈ L.domain i) (h : MDifferentiableAt 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, ℂ))
      (fun y ↦ (⟨y, σ y⟩ : TotalSpace ℂ L.bundleCore.Fiber)) x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (L.coeff σ i) x := by
  have : MemTrivializationAtlas (L.bundleCore.localTriv i) := ⟨i, rfl⟩
  exact ((L.bundleCore.localTriv i).mdifferentiableAt_section_iff 𝓘(ℝ, E) σ hi).mp h

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The derivative in an arbitrary frame. -/
theorem factor_mul_chernDerivative {σ : M → ℂ} {x : M} {i : ι}
    (hi : x ∈ L.domain i) (h : MDifferentiableAt 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, ℂ))
      (fun y ↦ (⟨y, σ y⟩ : TotalSpace ℂ L.bundleCore.Fiber)) x) (v : E) :
    L.factor (L.indexAt x) i x * chernDerivative a σ x v =
      mvfderiv 𝓘(ℝ, E) (L.coeff σ i) x v + lineForm a i x v * L.coeff σ i x := by
  have hx := L.mem_domain x
  have hc := lineForm_change a hx hi v
  have he : L.coeff σ i =ᶠ[𝓝 x] fun y ↦ L.factor (L.indexAt x) i y *
      L.coeff σ (L.indexAt x) y := by
    filter_upwards [(L.domain (L.indexAt x)).isOpen.eventually_mem hx,
      (L.domain i).isOpen.eventually_mem hi] with y hy hy'
    exact L.coeff_change σ hy hy'
  have hd : mvfderiv 𝓘(ℝ, E) (L.coeff σ i) x v = L.factor (L.indexAt x) i x *
      mvfderiv 𝓘(ℝ, E) (L.coeff σ (L.indexAt x)) x v +
        mvfderiv 𝓘(ℝ, E) (L.factor (L.indexAt x) i) x v * L.coeff σ (L.indexAt x) x :=
    (DFunLike.congr_fun he.mfderiv_eq v).trans (mvfderiv_mul_complex
      ((contMDiffAt_real (factor_smooth L hx hi)).mdifferentiableAt (by simp))
        (mdifferentiableAt_coeff hx h) v)
  have h1 : L.coeff σ i x = L.factor (L.indexAt x) i x * σ x := rfl
  rw [hd, h1, chernDerivative_apply, L.coeff_indexAt]
  linear_combination (σ x) * hc

/-- **The Chern connection** of a holomorphic line bundle with a metric. Its connection forms are
complex linear by `lineForm_I_smul` and have the real part `duᵢ` by `lineForm_re`. -/
def lineChernConnection : CovariantDerivative 𝓘(ℝ, E) ℂ L.bundleCore.Fiber where
  toFun σ x := chernDerivative (E := E) (M := M) a σ x
  isCovariantDerivativeOnUniv := by
    refine ⟨?_, ?_⟩
    · intro (σ : M → ℂ) (σ' : M → ℂ) x hσ hσ' _
      have hx := L.mem_domain x
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hc : L.coeff (fun y ↦ σ y + σ' y) (L.indexAt x) =
          fun y ↦ L.coeff σ (L.indexAt x) y + L.coeff σ' (L.indexAt x) y :=
        funext fun y ↦ mul_add _ _ _
      have h : mvfderiv 𝓘(ℝ, E) (L.coeff (fun y ↦ σ y + σ' y) (L.indexAt x)) x v =
          mvfderiv 𝓘(ℝ, E) (L.coeff σ (L.indexAt x)) x v +
            mvfderiv 𝓘(ℝ, E) (L.coeff σ' (L.indexAt x)) x v := by
        rw [hc]
        exact DFunLike.congr_fun ((mdifferentiableAt_coeff hx hσ).hasMFDerivAt.add
          (mdifferentiableAt_coeff hx hσ').hasMFDerivAt).mfderiv v
      change chernDerivative a (fun y ↦ σ y + σ' y) x v =
        (chernDerivative a σ x v + chernDerivative a σ' x v : ℂ)
      rw [chernDerivative_apply, chernDerivative_apply, chernDerivative_apply, h]
      ring
    · intro (σ : M → ℂ) g x hσ hg _
      have hx := L.mem_domain x
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hgc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ (g y : ℂ)) x :=
        (Complex.ofRealCLM.differentiableAt.mdifferentiableAt).comp x hg
      have hc : L.coeff (fun y ↦ (g y : ℂ) * σ y) (L.indexAt x) =
          fun y ↦ (g y : ℂ) * L.coeff σ (L.indexAt x) y :=
        funext fun y ↦ mul_left_comm _ _ _
      have hgd : mvfderiv 𝓘(ℝ, E) (fun y ↦ (g y : ℂ)) x v = (mvfderiv 𝓘(ℝ, E) g x v : ℂ) :=
        DFunLike.congr_fun (HasMFDerivAt.comp x (g := Complex.ofRealCLM)
          Complex.ofRealCLM.hasFDerivAt.hasMFDerivAt hg.hasMFDerivAt).mfderiv v
      have h := mvfderiv_mul_complex hgc (mdifferentiableAt_coeff hx hσ) v
      rw [← hc, hgd, L.coeff_indexAt] at h
      change chernDerivative a (fun y ↦ (g y : ℂ) * σ y) x v =
        ((g x : ℂ) * chernDerivative a σ x v + (mvfderiv 𝓘(ℝ, E) g x v : ℂ) * σ x : ℂ)
      rw [chernDerivative_apply, chernDerivative_apply, h]
      ring

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem lineChernConnection_apply (σ : ∀ x, L.bundleCore.Fiber x) (x : M) :
    lineChernConnection a σ x = chernDerivative (E := E) (M := M) a σ x := rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The Chern connection commutes with complex scalars. -/
theorem isComplexLinear_lineChernConnection : IsComplexLinear (lineChernConnection a) := by
  intro (σ : M → ℂ) x hσ c (v : E)
  have hx := L.mem_domain x
  have hc : L.coeff (fun y ↦ c * σ y) (L.indexAt x) =
      fun y ↦ c * L.coeff σ (L.indexAt x) y := funext fun y ↦ mul_left_comm _ _ _
  have h := mvfderiv_mul_complex (mdifferentiableAt_const (c := c))
    (mdifferentiableAt_coeff hx hσ) v
  have h0 : mvfderiv 𝓘(ℝ, E) (fun _ : M ↦ c) x v = 0 :=
    DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ)) (c := c) (x := x)) v
  rw [h0, zero_mul, add_zero, ← hc] at h
  change chernDerivative a (fun y ↦ c * σ y) x v = c * chernDerivative a σ x v
  rw [chernDerivative_apply, chernDerivative_apply, h]
  ring

section Curvature

variable [T2Space M]

/-- Near a point the connection form of a frame extends to a smooth form on the manifold, and its
derivative is `-i` times the curvature form of the metric. -/
theorem exists_local_potential {i : ι} {x : M} (hi : x ∈ L.domain i) :
    ∃ θ : SmoothForm 𝓘(ℝ, E) M ℂ 1, ∀ᶠ y in 𝓝 x, (∀ v : E, θ.val y ![v] = lineForm a i y v) ∧
      ∀ w : Fin 2 → TangentSpace 𝓘(ℝ, E) y, (mextDerivₗ 𝓘(ℝ, E) 1 θ).val y w =
        -Complex.I * (a.form.val y w : ℂ) := by
  have hs := a.smooth_near hi
  obtain ⟨u, hu, hue⟩ := extend_germ hs
  obtain ⟨η, hη⟩ := gauge_local (z := fun _ ↦ 0) hs (Eventually.of_forall fun _ ↦ contMDiffAt_const)
  let g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ := ⟨u, hu⟩
  let α := mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction g)
  refine ⟨SmoothForm.mapCoeff Complex.ofRealCLM α -
    Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM η, ?_⟩
  filter_upwards [hη, hue.eventuallyEq_nhds, hs, (L.domain i).isOpen.eventually_mem hi]
    with y hy hye hsy hyi
  have hmap {k : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M ℝ k) (w : Fin k → TangentSpace 𝓘(ℝ, E) y) :
      (SmoothForm.mapCoeff Complex.ofRealCLM φ).val y w = (φ.val y w : ℂ) := by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    rfl
  constructor
  · intro v
    have hα : α.val y ![v] = mvfderiv 𝓘(ℝ, E) (a.u i) y v := by
      refine (mextDerivₗ_zero_apply (SmoothForm.ofFunction g) y v).trans ?_
      rw [SmoothForm.ofFunction_apply_zero]
      exact DFunLike.congr_fun hye.mfderiv_eq v
    have hη' : η.val y ![v] = mvfderiv 𝓘(ℝ, E) (a.u i) y (Complex.I • v : E) := by
      rw [hy.1]
      have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
          (SurfaceAnalysis.Curvature.gauge (a.u i) fun _ ↦ 0) y :=
        (gauge_smooth hsy contMDiffAt_const).mdifferentiableAt (by simp)
      have him := DFunLike.congr_fun (HasMFDerivAt.comp y (g := Complex.imCLM)
        Complex.imCLM.hasFDerivAt.hasMFDerivAt hd.hasMFDerivAt).mfderiv (Complex.I • v : E)
      have hre := DFunLike.congr_fun (HasMFDerivAt.comp y (g := Complex.reCLM)
        Complex.reCLM.hasFDerivAt.hasMFDerivAt hd.hasMFDerivAt).mfderiv v
      rw [gauge_im] at him
      have hz : (Complex.reCLM ∘ SurfaceAnalysis.Curvature.gauge (a.u i) fun _ ↦ 0) =
          fun _ ↦ 0 := by
        funext t
        simp [SurfaceAnalysis.Curvature.gauge]
      rw [hz] at hre
      have h0 := DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (c := (0 : ℝ))
        (x := y)) v
      exact (congrArg₂ (fun p q : ℝ ↦ p - q) him.symm (hre.symm.trans h0)).trans (sub_zero _)
    refine (show _ = (SmoothForm.mapCoeff Complex.ofRealCLM α).val y ![v] - Complex.I *
      (SmoothForm.mapCoeff Complex.ofRealCLM η).val y ![v] from rfl).trans ?_
    rw [lineForm_apply, ← hα, ← hη']
    exact congrArg₂ (fun p q : ℂ ↦ p - Complex.I * q) (hmap α _) (hmap η _)
  · intro w
    have h0 : mextDerivₗ 𝓘(ℝ, E) 1 α = 0 := mextDeriv_mextDeriv _
    rw [map_sub, SmoothForm.mextDerivₗ_mapCoeff, h0, map_zero, zero_sub]
    rw [SmoothForm.mextDerivₗ_smul, SmoothForm.mextDerivₗ_mapCoeff]
    have hf : (mextDerivₗ 𝓘(ℝ, E) 1 η).val y w = a.form.val y w := by
      rw [mextDerivₗ_apply, hy.2, a.form_apply hyi]
    refine (show _ = -(Complex.I * (SmoothForm.mapCoeff Complex.ofRealCLM
      (mextDerivₗ 𝓘(ℝ, E) 1 η)).val y w) from rfl).trans ?_
    rw [hmap, hf, neg_mul]

/-- The Chern connection is smooth. -/
instance : CovariantDerivative.ContMDiffCovariantDerivative (lineChernConnection a) ∞ where
  contMDiff := by
    refine ⟨fun {σ} hσ x _ ↦ ContMDiffAt.contMDiffWithinAt ?_⟩
    have hx := L.mem_domain x
    let i := L.indexAt x
    let s : M → ℂ := σ
    have hσ' (y : M) : ContMDiffAt 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, ℂ)) ∞
        (fun y ↦ (⟨y, σ y⟩ : TotalSpace ℂ L.bundleCore.Fiber)) y :=
      (hσ y (Set.mem_univ y)).contMDiffAt Filter.univ_mem
    have : MemTrivializationAtlas (L.bundleCore.localTriv i) := ⟨i, rfl⟩
    have hc : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (L.coeff s i) y := by
      filter_upwards [(L.domain i).isOpen.eventually_mem hx] with y hy
      exact ((L.bundleCore.localTriv i).contMDiffAt_section_iff hy).mp (hσ' y)
    obtain ⟨f, hf, hfe⟩ := extend_germ hc
    obtain ⟨θ, hθ⟩ := exists_local_potential a hx
    let g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ := ⟨f, hf⟩
    let ψ : SmoothForm 𝓘(ℝ, E) M ℂ 1 := mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction g) +
      mulForm θ (SmoothForm.ofFunction g)
    have hψ : ∀ᶠ y in 𝓝 x, ∀ v : E, ψ.val y ![v] =
        L.factor (L.indexAt y) i y * chernDerivative a s y v := by
      filter_upwards [hfe.eventuallyEq_nhds, hθ, (L.domain i).isOpen.eventually_mem hx]
        with y hy hθy hyi v
      rw [factor_mul_chernDerivative a hyi ((hσ' y).mdifferentiableAt (by simp))]
      refine congrArg₂ (fun p q : ℂ ↦ p + q) ?_ ?_
      · refine (mextDerivₗ_zero_apply (SmoothForm.ofFunction g) y v).trans ?_
        rw [SmoothForm.ofFunction_apply_zero]
        exact DFunLike.congr_fun hy.mfderiv_eq v
      · refine (mulForm_zero_right_apply _ θ y ![v]).trans ?_
        rw [hθy.1 v]
        exact congrArg (lineForm a i y v * ·)
          ((congrFun (SmoothForm.ofFunction_apply_zero _) y).trans hy.self_of_nhds)
    have hsm := (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp ψ.isSmoothForm) x
    refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, contMDiffAt_clm_apply.mpr fun v ↦ ?_⟩
    refine (hsm ![v]).congr_of_eventuallyEq ?_
    filter_upwards [hψ, (L.domain i).isOpen.eventually_mem hx] with y hy hyi
    have hv : (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type) x).symmL ℝ y ∘ ![v] =
        ![(trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type) x).symmL ℝ y v] := by
      funext k
      fin_cases k
      rfl
    rw [hv]
    refine Eq.trans ?_ (hy _).symm
    exact (trivializationAt ℂ L.bundleCore.Fiber x).continuousLinearMapAt_apply_of_mem ℝ hyi _

/-- The frame of a line bundle on the domain of an index. -/
def lineFrame (L : LineCocycle E M ι) (i : ι) : Trivialization ℂ (π ℂ L.bundleCore.Fiber) :=
  L.bundleCore.localTriv i

instance (i : ι) : MemTrivializationAtlas (lineFrame L i) := ⟨i, rfl⟩

theorem endTrace_complex (A : End ℂ) : endTrace ℂ A = A 1 := by
  have h : (A : ℂ →ₗ[ℂ] ℂ) = A 1 • LinearMap.id := by
    ext
    simp
  rw [endTrace_apply, h, map_smul, LinearMap.trace_id, Module.finrank_self]
  simp

/-- The trace of the connection matrix is the connection form of the frame. -/
theorem trace_frameConnectionForm (i : ι) (y : frameDomain (lineFrame L i)) (v : E) :
    (SmoothForm.mapCoeff (realTrace ℂ)
      (frameConnectionForm (lineChernConnection a) (lineFrame L i))).val y ![v] =
        lineForm a i y.1 v := by
  have hy : y.1 ∈ L.domain i := y.2
  let σ : M → ℂ := fun z ↦ (lineFrame L i).symm z 1
  have hσ := (smoothSectionAt_symm (F := E) (lineFrame L i) y.2 1).mdifferentiableAt (by simp)
  have h1 : L.coeff σ i =ᶠ[𝓝 y.1] fun _ ↦ 1 := by
    filter_upwards [(L.domain i).isOpen.eventually_mem hy] with z hz
    exact congrArg Prod.snd ((lineFrame L i).apply_mk_symm hz 1)
  have h := factor_mul_chernDerivative a (σ := σ) hy hσ v
  rw [h1.self_of_nhds, mul_one] at h
  have h0 : mvfderiv 𝓘(ℝ, E) (L.coeff σ i) y.1 v = 0 :=
    (DFunLike.congr_fun h1.mfderiv_eq v).trans (DFunLike.congr_fun
      (mfderiv_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ)) (c := (1 : ℂ)) (x := y.1)) v)
  rw [h0, zero_add] at h
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  refine (endTrace_complex _).trans ?_
  rw [frameConnectionForm_apply _ _ (isComplexLinear_lineChernConnection a)]
  refine (congrFun ((lineFrame L i).coe_linearMapAt_of_mem hy) _).trans ?_
  have hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (frameInclusion (F := E) (lineFrame L i)) y v = v :=
    TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E)) y v
  refine Eq.trans ?_ h
  exact congrArg (fun w ↦ L.factor (L.indexAt y.1) i y.1 * chernDerivative a σ y.1 w) hv

/-- **The curvature of the Chern connection** is the curvature form of the metric:
`i Ω = -2i ∂∂̄u` in every frame. -/
theorem curvature_lineChernConnection (i : ι) :
    Complex.I • SmoothForm.mapCoeff (realTrace ℂ)
      (curvature (frameConnectionForm (lineChernConnection a) (lineFrame L i))) =
        SmoothForm.mpullback (frameInclusion (F := E) (lineFrame L i))
          (frameInclusion (F := E) (lineFrame L i)).contMDiff
            (SmoothForm.mapCoeff Complex.ofRealCLM a.form) := by
  let Γ := frameConnectionForm (lineChernConnection a) (lineFrame L i)
  let t := SmoothForm.mapCoeff (realTrace ℂ) Γ
  let j := frameInclusion (F := E) (lineFrame L i)
  have hd : SmoothForm.mapCoeff (realTrace ℂ) (curvature Γ) = mextDerivₗ 𝓘(ℝ, E) 1 t :=
    trace_curvature (realTrace ℂ) realTrace_mul_comm Γ
  refine (congrArg (Complex.I • ·) hd).trans ?_
  refine Subtype.ext (funext fun y ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
  obtain ⟨θ, hθ⟩ := exists_local_potential a (show y.1 ∈ L.domain i from y.2)
  have hev : ∀ᶠ z in 𝓝 y, t.val z = (SmoothForm.mpullback j j.contMDiff θ).val z := by
    filter_upwards [continuous_subtypeVal.continuousAt.eventually hθ] with z hz
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0] := by
      funext k
      fin_cases k
      rfl
    rw [hv, SmoothForm.mpullback_apply]
    refine (trace_frameConnectionForm a i z (v 0)).trans ((hz.1 (v 0)).symm.trans ?_)
    refine congrArg (θ.val z.1) (funext fun k ↦ ?_)
    fin_cases k
    exact (TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E)) z (v 0)).symm
  have hdt : (mextDerivₗ 𝓘(ℝ, E) 1 t).val y =
      (SmoothForm.mpullback j j.contMDiff (mextDerivₗ 𝓘(ℝ, E) 1 θ)).val y := by
    rw [← SmoothForm.mextDerivₗ_mpullback, mextDerivₗ_apply, mextDerivₗ_apply]
    exact mextDeriv_congr_of_eventuallyEq hev
  change Complex.I * (mextDerivₗ 𝓘(ℝ, E) 1 t).val y w = _
  rw [hdt, SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
  refine (congrArg (Complex.I * ·) (hθ.self_of_nhds.2 _)).trans ?_
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, neg_mul, mul_neg, ← mul_assoc,
    Complex.I_mul_I, neg_one_mul, neg_neg]
  rfl

/-- **The first Chern form of the Chern connection** of a metric on a holomorphic line bundle over a
compact Hausdorff complex manifold is the curvature form of the metric divided by `2π`. -/
theorem connectionChernForm_lineChernConnection [CompactSpace M] :
    (connectionChernForm (lineChernConnection a) (isComplexLinear_lineChernConnection a) 1).val =
      (2 * Real.pi : ℂ)⁻¹ • SmoothForm.mapCoeff Complex.ofRealCLM a.form := by
  let c : ℂ := (2 * Real.pi : ℂ)⁻¹
  let ψ : complexClosedForms E M (2 * 1) :=
    ⟨c • SmoothForm.mapCoeff Complex.ofRealCLM a.form, by
      change mextDerivₗ 𝓘(ℝ, E) 2 (c • SmoothForm.mapCoeff Complex.ofRealCLM a.form) = 0
      rw [SmoothForm.mextDerivₗ_smul, SmoothForm.mextDerivₗ_mapCoeff,
        (mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, E) _).mp a.closed, map_zero, smul_zero]⟩
  have hψ : IsPowerForm (lineChernConnection a) 1 ψ := by
    rintro e ⟨i, rfl⟩
    have h := congrArg (c • ·) (curvature_lineChernConnection a i)
    have hp : SmoothForm.mpullback (frameInclusion (F := E) (lineFrame L i))
        (frameInclusion (F := E) (lineFrame L i)).contMDiff ψ.val =
          c • SmoothForm.mpullback (frameInclusion (F := E) (lineFrame L i))
            (frameInclusion (F := E) (lineFrame L i)).contMDiff
              (SmoothForm.mapCoeff Complex.ofRealCLM a.form) := by
      refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
      rw [SmoothForm.mpullback_apply]
      change _ = c • (SmoothForm.mpullback _ _ _).val x v
      rw [SmoothForm.mpullback_apply]
      rfl
    refine hp.trans (h.symm.trans ?_)
    change c • Complex.I • _ = localPowerForm (lineChernConnection a) (lineFrame L i) 1
    rw [localPowerForm, pow_one, curvaturePower_one, smul_smul, mul_comm c, div_eq_mul_inv]
  have hu := (isPowerForm_connectionPowerForm (lineChernConnection a)
    (isComplexLinear_lineChernConnection a) 1).unique _ hψ
  rw [connectionChernForm, newtonForm_one, hu]

end Curvature

end IndexInterop.ChernWeil
