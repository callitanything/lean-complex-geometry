module

public import ComplexGeometryHRR.ChernWeil.FrameConnection
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Trace forms in a frame

On the domain of a frame with connection matrix `Γ` the trace forms of the ambient connection are
the traces of the powers of `Ω = dΓ + Γ ∧ Γ`.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti AtiyahSinger Bundle Filter TopologicalSpace
open scoped Bundle Manifold ContDiff Topology

section Coefficients

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 2 N]
  {B C : Type*} [NormedRing B] [NormedAlgebra ℝ B] [NormedRing C] [NormedAlgebra ℝ C] {k l : ℕ}
  (Φ : B →L[ℝ] C) (hΦ : ∀ a b, Φ (a * b) = Φ a * Φ b)

/-- Two successive maps of the coefficients. -/
theorem mapCoeff_mapCoeff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {τ : C →L[ℝ] W}
    {τ' : B →L[ℝ] W} (h : ∀ a, τ (Φ a) = τ' a) (θ : SmoothForm I N B k) :
    SmoothForm.mapCoeff τ (SmoothForm.mapCoeff Φ θ) = SmoothForm.mapCoeff τ' θ := by
  apply Subtype.ext
  ext x v
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  exact h _

include hΦ

theorem mapCoeff_mulForm (θ : SmoothForm I N B k) (η : SmoothForm I N B l) :
    SmoothForm.mapCoeff Φ (mulForm θ η) =
      mulForm (SmoothForm.mapCoeff Φ θ) (SmoothForm.mapCoeff Φ η) := by
  apply Subtype.ext
  ext x v
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_wedgeWith,
    SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply, RoughForm.wedgeWith_apply, map_smul,
    map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, hΦ]

/-- A multiplicative map of the coefficients commutes with the powers of the curvature. -/
theorem mapCoeff_curvaturePower (A : SmoothForm I N B 1) (p : SmoothForm I N B 0) (k : ℕ) :
    SmoothForm.mapCoeff Φ (curvaturePower A p k) =
      curvaturePower (SmoothForm.mapCoeff Φ A) (SmoothForm.mapCoeff Φ p) k := by
  have hc : SmoothForm.mapCoeff Φ (curvature A) = curvature (SmoothForm.mapCoeff Φ A) := by
    rw [curvature, map_add, curvature]
    exact congrArg₂ (· + ·) (SmoothForm.mextDerivₗ_mapCoeff Φ A).symm (mapCoeff_mulForm Φ hΦ A A)
  induction k with
  | zero => rfl
  | succ k ih =>
    change SmoothForm.mapCoeff Φ (mulForm _ _) = mulForm _ _
    rw [mapCoeff_mulForm Φ hΦ, ih, hc]

end Coefficients

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]
  {E : M → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [TopologicalSpace (TotalSpace G E)]
  [FiberBundle G E] [VectorBundle ℂ G E]
  [VectorBundle ℝ G E] [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable (P : SmoothSummand (F := F) (G := G) E V)
  (cov : CovariantDerivative 𝓘(ℝ, F) G E)
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (e : Trivialization G (π G E))
  [MemTrivializationAtlas e]

/-- The endomorphisms of the model fiber act on the ambient space. -/
def SmoothSummand.modelEnd : End G →L[ℝ] End V :=
  (((ContinuousLinearMap.compL ℂ V G V P.modelIncl).comp
    ((ContinuousLinearMap.compL ℂ V G G).flip P.modelProj)) : End G →L[ℂ] End V).restrictScalars ℝ

omit [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [VectorBundle ℂ G E]
  [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)] [FiniteDimensional ℂ V] [FiniteDimensional ℝ F]
  [FiniteDimensional ℂ G] [VectorBundle ℝ G E] in
theorem SmoothSummand.modelEnd_apply (a : End G) (u : V) :
    P.modelEnd a u = P.modelIncl (a (P.modelProj u)) := rfl

omit [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [VectorBundle ℂ G E]
  [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)] [FiniteDimensional ℂ V] [FiniteDimensional ℝ F]
  [FiniteDimensional ℂ G] [VectorBundle ℝ G E] in
theorem SmoothSummand.modelEnd_mul (a b : End G) :
    P.modelEnd (a * b) = P.modelEnd a * P.modelEnd b :=
  ContinuousLinearMap.ext fun u ↦
    congrArg (fun w ↦ P.modelIncl (a w)) (P.modelProj_incl (b (P.modelProj u))).symm

omit [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [VectorBundle ℂ G E]
  [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)] [FiniteDimensional ℝ F] [VectorBundle ℝ G E] in
theorem SmoothSummand.trace_modelEnd (a : End G) : endTrace V (P.modelEnd a) = endTrace G a := by
  rw [endTrace_apply, endTrace_apply]
  have h := LinearMap.trace_comp_comm' (R := ℂ)
    (a.toLinearMap.comp P.modelProj.toLinearMap) P.modelIncl.toLinearMap
  refine h.trans (congrArg (LinearMap.trace ℂ G) (LinearMap.ext fun w ↦ ?_))
  exact congrArg a (P.modelProj_incl w)

omit [FiniteDimensional ℝ F] in
/-- A function with endomorphism values given by its columns is smooth. -/
theorem contMDiff_of_columns {N : Type} [TopologicalSpace N]
    [ChartedSpace F N] {T : N → V →ₗ[ℂ] V}
    (hT : ∀ u, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ fun x ↦ T x u) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, End V) ∞ fun x ↦ (T x).toContinuousLinearMap := by
  have h : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, End V) ∞ fun x ↦ ∑ a, matrixColumn a
      (T x (Module.finBasis ℂ V a)) :=
    contMDiff_finsetSum fun a _ ↦ (matrixColumn a).contDiff.contMDiff.comp (hT _)
  exact h.congr fun x ↦ (sum_matrixColumn (T x)).symm

/-- The map from the model fiber to the image of the bundle. -/
def frameMap : C^∞⟮𝓘(ℝ, F), frameDomain e; 𝓘(ℝ, End V), End V⟯ :=
  ⟨fun x ↦ ((P.incl.toLinear x.1).comp ((e.symmₗ ℂ x.1).comp
      P.modelProj.toLinearMap)).toContinuousLinearMap, contMDiff_of_columns fun u x ↦ by
    have h := (P.incl.smooth _ x.1 (smoothSectionAt_symm e x.2 (P.modelProj u))).comp x
      (contMDiff_subtypeVal (n := ∞)).contMDiffAt
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    exact congrArg (P.incl.toLinear y.1) (e.symmₗ_apply y.2 _)⟩

/-- The map from the ambient space to the image of the model fiber. -/
def coframeMap : C^∞⟮𝓘(ℝ, F), frameDomain e; 𝓘(ℝ, End V), End V⟯ :=
  ⟨fun x ↦ (P.modelIncl.toLinearMap.comp ((e.linearMapAt ℂ x.1).comp
      (P.proj x.1))).toContinuousLinearMap, contMDiff_of_columns fun u x ↦ by
    have h := ((smoothSectionAt_iff e x.2).mp (P.smooth_proj u x.1)).comp x
      (contMDiff_subtypeVal (n := ∞)).contMDiffAt
    refine ((P.modelIncl.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp x
      h).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    exact congrArg P.modelIncl (congrFun (e.coe_linearMapAt_of_mem y.2) _)⟩

omit [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [FiniteDimensional ℂ G] [FiniteDimensional ℝ F] in
theorem frameMap_mul_coframeMap (x : frameDomain e) :
    frameMap P e x * coframeMap P e x = P.projection x.1 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  change P.incl.toLinear x.1 (e.symmₗ ℂ x.1 (P.modelProj (P.modelIncl
    (e.linearMapAt ℂ x.1 (P.proj x.1 u))))) = P.incl.toLinear x.1 (P.proj x.1 u)
  rw [P.modelProj_incl, e.symmₗ_linearMapAt x.2]

omit [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [FiniteDimensional ℂ G] [FiniteDimensional ℝ F] in
theorem coframeMap_mul_frameMap (x : frameDomain e) :
    coframeMap P e x * frameMap P e x = P.modelEnd 1 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  change P.modelIncl (e.linearMapAt ℂ x.1 (P.proj x.1 (P.incl.toLinear x.1
    (e.symmₗ ℂ x.1 (P.modelProj u))))) = P.modelIncl (P.modelProj u)
  rw [P.proj_incl, e.linearMapAt_symmₗ x.2]

omit [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M] [VectorBundle ℂ G E]
  [ContMDiffVectorBundle ∞ G E 𝓘(ℝ, F)] [FiniteDimensional ℝ F] [FiniteDimensional ℂ G]
  [VectorBundle ℝ G E] in
/-- The derivative of a function with values in the image of the bundle. -/
theorem mvfderiv_projection_apply {f : M → V} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, V) f x) (v : TangentSpace 𝓘(ℝ, F) x) :
    mvfderiv 𝓘(ℝ, F) (fun y ↦ P.projection y (f y)) x v =
      mvfderiv 𝓘(ℝ, F) (fun y ↦ P.projection y (f x)) x v +
        P.projection x (mvfderiv 𝓘(ℝ, F) f x v) := by
  have hb : IsBoundedBilinearMap ℝ fun q : End V × V ↦ q.1 q.2 :=
    { add_left := fun _ _ _ ↦ rfl
      smul_left := fun c a u ↦ by rw [real_smul_eq]; rfl
      add_right := fun a u u' ↦ map_add a u u'
      smul_right := fun c a u ↦ map_smul a (c : ℂ) u
      bound := ⟨1, one_pos, fun a u ↦ by simpa using a.le_opNorm u⟩ }
  have hp : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, End V) P.projection x :=
    P.projection.contMDiff.mdifferentiable (by simp) x
  have hq : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, End V × V) (fun y ↦ (P.projection y, f y)) x
      ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, End V) P.projection x).prod (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f x)) :=
    ⟨hp.hasMFDerivAt.1.prodMk hf.hasMFDerivAt.1, hp.hasMFDerivAt.2.prodMk hf.hasMFDerivAt.2⟩
  have H := HasMFDerivAt.comp x (g := fun q : End V × V ↦ q.1 q.2)
    (hb.hasFDerivAt (P.projection x, f x)).hasMFDerivAt hq
  have h : mvfderiv 𝓘(ℝ, F) (fun y ↦ P.projection y (f y)) x v =
      P.projection x (mvfderiv 𝓘(ℝ, F) f x v) + (mvfderiv 𝓘(ℝ, F) P.projection x v : End V) (f x) :=
    DFunLike.congr_fun H.mfderiv v
  let L : End V →L[ℝ] V := (ContinuousLinearMap.apply ℂ V (f x)).restrictScalars ℝ
  have h' := mvfderiv_clm L P.projection x v
  rw [h, add_comm]
  exact congrArg (· + P.projection x (mvfderiv 𝓘(ℝ, F) f x v)) h'.symm

/-- The frame is parallel between `d + Γ` and the ambient connection. -/
theorem isParallel_frameMap (hc : IsComplexLinear cov) :
    IsParallel (SmoothForm.mpullback (frameInclusion e) (frameInclusion (F := F) e).contMDiff
        (ambientConnection P cov))
      (SmoothForm.mapCoeff P.modelEnd (frameConnectionForm cov e))
      (SmoothForm.ofFunction (frameMap P e)) := by
  rw [isParallel_iff_apply]
  intro x v
  refine ContinuousLinearMap.ext fun u ↦ ?_
  let w := P.modelProj u
  let v' : TangentSpace 𝓘(ℝ, F) x.1 := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (frameInclusion (F := F) e) x (v 0)
  let s (y : M) : E y := e.symm y w
  let f (y : M) : V := P.incl.toLinear y (s y)
  have hs : SmoothSectionAt (F := F) (G := G) E s x.1 := smoothSectionAt_symm e x.2 w
  have hf : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, V) f x.1 :=
    (P.incl.smooth s x.1 hs).mdifferentiableAt (by simp)
  have hS (y : frameDomain e) (u : V) : frameMap P e y u =
      P.incl.toLinear y.1 (e.symm y.1 (P.modelProj u)) :=
    congrArg (P.incl.toLinear y.1) (e.symmₗ_apply y.2 _)
  -- the derivative of the frame
  have hD : (mextDerivₗ 𝓘(ℝ, F) 0 (SmoothForm.ofFunction (frameMap P e))).val x v u =
      mvfderiv 𝓘(ℝ, F) f x.1 v' := by
    rw [mextDeriv_ofFunction_apply]
    have hi : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (frameInclusion (F := F) e) x :=
      (frameInclusion (F := F) e).contMDiff.mdifferentiable (by simp) x
    have h := DFunLike.congr_fun (hf.hasMFDerivAt.comp x hi.hasMFDerivAt).mfderiv (v 0)
    have hg : (fun y : frameDomain e ↦ frameMap P e y u) = f ∘ frameInclusion (F := F) e :=
      funext fun y ↦ hS y u
    rw [hg]
    exact h
  have hPf (y : M) : P.projection y (f y) = f y := congrArg (P.incl.toLinear y) (P.proj_incl y _)
  have hprod : mvfderiv 𝓘(ℝ, F) f x.1 v' =
      mvfderiv 𝓘(ℝ, F) (fun y ↦ P.projection y (f x.1)) x.1 v' +
      P.projection x.1 (mvfderiv 𝓘(ℝ, F) f x.1 v') := by
    have h := mvfderiv_projection_apply P hf v'
    rwa [show (fun y ↦ P.projection y (f y)) = f from funext hPf] at h
  have hcov := congrArg (P.incl.toLinear x.1) (cov_eq cov P hc hs v')
  rw [map_add] at hcov
  have hS0 : (SmoothForm.ofFunction (frameMap P e)).val x 0 = frameMap P e x :=
    congrFun (SmoothForm.ofFunction_apply_zero _) x
  -- the connection matrix
  have hΓ : (SmoothForm.ofFunction (frameMap P e)).val x 0
      ((SmoothForm.mapCoeff P.modelEnd (frameConnectionForm cov e)).val x v u) =
        P.incl.toLinear x.1 (cov s x.1 v') := by
    rw [hS0, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      P.modelEnd_apply, frameConnectionForm_apply cov e hc, hS, P.modelProj_incl]
    exact congrArg (P.incl.toLinear x.1) ((e.symmₗ_apply (R := ℂ) x.2 _).symm.trans
      (e.symmₗ_linearMapAt x.2 _))
  -- the ambient connection
  have hA : (SmoothForm.mpullback (frameInclusion e) (frameInclusion (F := F) e).contMDiff
      (ambientConnection P cov)).val x v ((SmoothForm.ofFunction (frameMap P e)).val x 0 u) =
        P.incl.toLinear x.1 (ambientDerivative cov P hc x.1 v' (f x.1)) -
          mvfderiv 𝓘(ℝ, F) (fun y ↦ P.projection y (f x.1)) x.1 v' +
            P.projection x.1 (mvfderiv 𝓘(ℝ, F) (fun y ↦ P.projection y (f x.1)) x.1 v') := by
    rw [hS0, hS, SmoothForm.mpullback_apply]
    refine (congrArg (fun a : End V ↦ a (f x.1)) (ambientConnection_apply P cov x.1 _)).trans ?_
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (derivativeForm_apply P cov hc x.1 _ _)
      (mextDeriv_ofFunction_apply P.projection x.1 _ _)) ?_
    exact congrArg (P.projection x.1) (mextDeriv_ofFunction_apply P.projection x.1 _ _)
  refine hD.trans (Eq.trans ?_ (congrArg₂ (· - ·) hΓ hA).symm)
  have h0 : P.projection x.1 (mvfderiv 𝓘(ℝ, F) (fun y ↦ P.projection y (f x.1)) x.1 v') = 0 := by
    have h := congrArg (P.projection x.1) hprod
    have hpp (z : V) : P.projection x.1 (P.projection x.1 z) = P.projection x.1 z :=
      congrArg (P.incl.toLinear x.1) (P.proj_incl x.1 _)
    rw [map_add, hpp] at h
    exact right_eq_add.mp h
  rw [hcov, h0, add_zero]
  change _ = P.projection x.1 (mvfderiv 𝓘(ℝ, F) f x.1 v') + _ - _
  nth_rewrite 1 [hprod]
  change _ = _ + P.incl.toLinear x.1 (ambientDerivative cov P hc x.1 v' (f x.1)) - _
  abel

/-- **The trace forms in a frame.** -/
theorem pullback_trace_ambientConnection
    (hc : IsComplexLinear cov) (k : ℕ) :
    SmoothForm.mpullback (frameInclusion e) (frameInclusion (F := F) e).contMDiff
      (SmoothForm.mapCoeff (realTrace V) (curvaturePower
        (ambientConnection P cov) (SmoothForm.ofFunction P.projection) k)) =
      SmoothForm.mapCoeff (realTrace G) (curvaturePower
        (frameConnectionForm cov e) (SmoothForm.ofFunction (ContMDiffMap.const 1)) k) := by
  have hST := ofFunction_mul (frameMap P e) (coframeMap P e)
    (P.projection.comp (frameInclusion e)) (frameMap_mul_coframeMap P e)
  have hTS := ofFunction_mul (coframeMap P e) (frameMap P e)
    (ContMDiffMap.const (P.modelEnd 1)) (coframeMap_mul_frameMap P e)
  have h1 : SmoothForm.mapCoeff P.modelEnd
      (SmoothForm.ofFunction (I := 𝓘(ℝ, F)) (M := frameDomain e)
      (ContMDiffMap.const 1)) = SmoothForm.ofFunction (ContMDiffMap.const (P.modelEnd 1)) := by
    apply Subtype.ext
    ext x v
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_ofFunction,
      SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, RoughForm.ofFunction_apply]
    rfl
  have hm := pullback_mapCoeff (frameInclusion (F := F) e).contMDiff
    (realTrace V) (curvaturePower
      (ambientConnection P cov) (SmoothForm.ofFunction P.projection) k)
  refine hm.trans ?_
  rw [pullback_curvaturePower, pullback_ofFunction, ← hST]
  refine (trace_curvaturePower_eq (realTrace V) realTrace_mul_comm
    (isParallel_frameMap P cov e hc) _ k).trans ?_
  rw [hTS, ← h1, ← mapCoeff_curvaturePower P.modelEnd P.modelEnd_mul]
  exact mapCoeff_mapCoeff P.modelEnd P.trace_modelEnd _

end IndexInterop.ChernWeil
