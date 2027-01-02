module

public import ComplexGeometry.Surface.Orientation.CollapseDegree
import ComplexGeometry.Manifold.DifferentialForm.ExtendZero
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
public import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
public import ComplexGeometry.Surface.Period.Pointwise.Volume
import ComplexGeometry.Manifold.Open.OpenRestriction

/-!
# A top form on the sphere with the same integral on every surface

There is a smooth form of degree four on the sphere whose pullback by the collapse of a coordinate
ball has integral one, for every compact complex surface and every holomorphic coordinate.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.SphereCollapse
open TauCeti TopologicalSpace Filter Set Metric Module Singular Topology SurfaceAnalysis.Pointwise
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

section Preserving

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2)

/-- A holomorphic map with invertible derivative preserves the orientations. -/
theorem isOrientationPreservingAt_of_bijective {f : X → Y} {x : X}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x)
    (hd : Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x)) :
    Manifold.Orientation.IsOrientationPreservingAt (surfaceOrientation E X hE)
      (surfaceOrientation F Y hF) f x := by
  let A : E →L[ℂ] F := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x
  let L : E ≃L[ℂ] F := (LinearEquiv.ofBijective A.toLinearMap hd).toContinuousLinearEquiv
  rw [Manifold.Orientation.isOrientationPreservingAt_iff]
  refine ⟨(L.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv, ?_, ?_⟩
  · ext v
    exact (MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ hf v).symm
  · rw [orientation_at, orientation_at]
    have h := L.toLinearEquiv.map_complexOrientation
    refine (Orientation.map_reindex _ _ _).trans ?_
    refine (congrArg _ h).trans ?_
    exact Orientation.reindex_finCongr_reindex_finCongr _ _ _

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, E) ∞ X]
  [IsManifold 𝓘(ℂ, F) ∞ Y] in
/-- A partial homeomorphism which is smooth in both directions has bijective derivatives. -/
private theorem bijective_mfderiv_of_symm {e : OpenPartialHomeomorph X Y}
    (h : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ e e.source)
    (h' : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ e.symm e.target) {x : X} (hx : x ∈ e.source) :
    Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) e x) :=
  OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
    ⟨h.mdifferentiableOn (by simp), h'.mdifferentiableOn (by simp)⟩ hx

end Preserving

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (hF : finrank ℂ F = 2)

attribute [local instance] realInner

/-- A holomorphic coordinate whose image contains the ball of radius two. -/
structure IsCoordinate {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (e : OpenPartialHomeomorph X F) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ e.symm e.target
  closedBall_subset : closedBall (0 : F) 2 ⊆ e.target

variable [Fact (finrank ℝ (WithLp 2 (F × ℝ)) = 4 + 1)]

/-- A form on the sphere which is a compactly supported form of integral one in the stereographic
coordinate. -/
theorem exists_sphereForm :
    ∃ (η : SmoothForm (𝓡 4) (Sphere F) ℝ 4) (θ : SmoothForm 𝓘(ℝ, F) F ℝ 4) (K : Set F),
      IsCompact K ∧ K ⊆ ball 0 1 ∧
      _root_.tsupport (α := F [⋀^Fin 4]→L[ℝ] ℝ) θ.val ⊆ K ∧
      (∀ y, η.val y ≠ 0 → ∃ z ∈ K, inverse z = y) ∧
      mpullback 𝓘(ℝ, F) (𝓡 4) inverse η.val = θ.val ∧
      integralTopForm (surfaceOrientation F F hF) θ.val = 1 := by
  obtain ⟨θ, hθ, hi⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one
    (surfaceOrientation F F hF) (0 : F) (ball_mem_nhds (0 : F) one_pos)
  let K := _root_.tsupport (α := F [⋀^Fin 4]→L[ℝ] ℝ) θ.val.val
  have hK : IsCompact K :=
    (mem_compactlySupportedForms 𝓘(ℝ, F)).mp
      (compactlySupportedClosedForms_le_compactlySupportedForms 𝓘(ℝ, F) 4 θ.property)
  let U : Opens (Sphere F) := ⟨{pole F}ᶜ, isOpen_compl_singleton⟩
  let c : U → F := fun y ↦ coordinate y.val
  have hc : ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ c := fun y ↦
    (contMDiffAt_coordinate (n := 4) y.property).comp y (contMDiff_subtypeVal y)
  have hcl : IsClosed (inverse '' K) :=
    (hK.image (contMDiff_inverse (n := 4)).continuous).isClosed
  obtain ⟨η, hη, hη₀⟩ := exists_form_extend_zero (SmoothForm.mpullback c hc θ.val) (by
    intro x hx
    have hxp : x = pole F := not_not.mp hx
    have hn : x ∉ inverse '' K := by
      rintro ⟨z, -, hz⟩
      exact inverse_ne_pole z (hz.trans hxp)
    filter_upwards [hcl.isOpen_compl.mem_nhds hn] with y hy hyU
    rw [SmoothForm.coe_mpullback]
    refine mpullback_apply_eq_zero ?_
    by_contra hne
    exact hy ⟨coordinate y, _root_.subset_tsupport (α := F [⋀^Fin 4]→L[ℝ] ℝ) _ hne,
      inverse_coordinate hyU⟩)
  have hval (y : Sphere F) (hy : y ∈ U) :
      η.val y = mpullback (𝓡 4) 𝓘(ℝ, F) coordinate θ.val.val y := by
    have hm := (contMDiffAt_coordinate (n := 4) hy).mdifferentiableAt (by simp)
    ext w
    refine (hη y hy w).trans ?_
    rw [SmoothForm.coe_mpullback]
    refine (mpullback_apply c θ.val.val ⟨y, hy⟩ w).trans ?_
    refine Eq.trans ?_ (mpullback_apply coordinate θ.val.val y w).symm
    refine congrArg (θ.val.val (coordinate y)) (funext fun i ↦ ?_)
    have h := mfderiv_comp (I := 𝓡 4) (I' := 𝓡 4) (I'' := 𝓘(ℝ, F)) (⟨y, hy⟩ : U)
      (g := coordinate) (f := (Subtype.val : U → Sphere F)) hm
      ((contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) _)
    refine (DFunLike.congr_fun h (w i)).trans ?_
    exact congrArg (mfderiv (𝓡 4) 𝓘(ℝ, F) coordinate y)
      (Manifold.mfderiv_subtype_val_apply (I := 𝓡 4) (⟨y, hy⟩ : U) (w i))
  refine ⟨η, θ.val, K, hK, hθ, subset_rfl, ?_, ?_, hi⟩
  · intro y hy
    by_cases hyU : y ∈ U
    · refine ⟨coordinate y, ?_, inverse_coordinate hyU⟩
      by_contra hn
      exact hy ((hval y hyU).trans (mpullback_apply_eq_zero
        (_root_.image_eq_zero_of_notMem_tsupport (α := F [⋀^Fin 4]→L[ℝ] ℝ) hn)))
    · exact absurd (hη₀ y hyU) hy
  · funext z
    have hid : coordinate ∘ inverse (F := F) = id := funext coordinate_inverse
    have hcm := (contMDiffAt_coordinate (n := 4) (inverse_ne_pole z)).mdifferentiableAt (by simp)
    have him := (contMDiff_inverse (F := F) (n := 4)).mdifferentiable (by simp) z
    have h := mpullback_comp_at him hcm θ.val.val
    rw [hid, mpullback_id] at h
    refine Eq.trans ?_ h.symm
    ext v
    rw [mpullback_apply, mpullback_apply, hval _ (inverse_ne_pole z)]

section Integral

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  (hE : finrank ℂ E = 2) {e : OpenPartialHomeomorph X F} (he : IsCoordinate (E := E) e)

include he

omit [FiniteDimensional ℂ F] [Fact (finrank ℝ (WithLp 2 (F × ℝ)) = 4 + 1)] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] in
/-- The derivative of a holomorphic coordinate is bijective. -/
theorem IsCoordinate.bijective_mfderiv {x : X} (hx : x ∈ e.source) :
    Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) e x) :=
  bijective_mfderiv_of_symm he.contMDiffOn he.contMDiffOn_symm hx

/-- The pullback of the sphere form by the collapse has the integral of the form in the
coordinate. -/
theorem integral_collapse {η : SmoothForm (𝓡 4) (Sphere F) ℝ 4} {θ : SmoothForm 𝓘(ℝ, F) F ℝ 4}
    {K : Set F} (hK : IsCompact K) (hKb : K ⊆ ball 0 1)
    (hθ : _root_.tsupport (α := F [⋀^Fin 4]→L[ℝ] ℝ) θ.val ⊆ K)
    (hη : ∀ y, η.val y ≠ 0 → ∃ z ∈ K, inverse z = y)
    (hηθ : mpullback 𝓘(ℝ, F) (𝓡 4) inverse η.val = θ.val) :
    integralTopForm (surfaceOrientation E X hE) (mpullback 𝓘(ℝ, E) (𝓡 4) (collapse e) η.val) =
      integralTopForm (surfaceOrientation F F hF) θ.val := by
  let B : Opens F := ⟨ball 0 1, isOpen_ball⟩
  have hBt : ball (0 : F) 1 ⊆ e.target :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans
      he.closedBall_subset
  let j : B → X := fun z ↦ e.symm z.val
  have hj : IsOpenEmbedding j := by
    have h := e.symm.isOpenEmbedding_restrict
    exact h.comp (IsOpenEmbedding.inclusion hBt (isOpen_ball.preimage continuous_subtypeVal))
  have hjm : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ j := fun z ↦
    (he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (hBt z.property))).comp z
      (contMDiff_subtypeVal z)
  have hjc : collapse e ∘ j = inverse ∘ (Subtype.val : B → F) := by
    funext z
    have hz := hBt z.property
    have hn : ‖e (e.symm z.val)‖ < 1 := by
      rw [e.right_inv hz]
      exact mem_ball_zero_iff.mp z.property
    exact (collapse_of_norm_lt_one e (e.map_target hz) hn).trans (congrArg _ (e.right_inv hz))
  have her := contMDiffOn_real e.open_source he.contMDiffOn
  have hf := contMDiff_collapse (n := 4) e her he.closedBall_subset
  have hs : _root_.tsupport (α := E [⋀^Fin 4]→L[ℝ] ℝ)
      (mpullback 𝓘(ℝ, E) (𝓡 4) (collapse e) η.val) ⊆ range j := by
    have hc : IsClosed (e.symm '' K) :=
      (hK.image_of_continuousOn (e.continuousOn_symm.mono (hKb.trans hBt))).isClosed
    refine (closure_minimal ?_ hc).trans ?_
    · intro x hx
      have hx' : η.val (collapse e x) ≠ 0 := fun h ↦ hx (mpullback_apply_eq_zero h)
      obtain ⟨z, hz, hzx⟩ := hη _ hx'
      have hn := mem_of_collapse_snd_neg e (x := x) (by
        rw [← hzx]
        exact inverse_snd_neg (by simpa using hKb hz))
      have h := Function.LeftInverse.injective coordinate_inverse
        (hzx.trans (collapse_of_norm_lt_one e hn.1 hn.2))
      exact ⟨z, hz, by rw [h, e.left_inv hn.1]⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hKb hz⟩, rfl⟩
  have hp (z : B) : Manifold.Orientation.IsOrientationPreservingAt (surfaceOrientation F B hF)
      (surfaceOrientation E X hE) j z := by
    refine isOrientationPreservingAt_of_bijective hF hE (hjm.mdifferentiable (by simp) z) ?_
    have hz := hBt z.property
    have hi := isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := F) B z
    have hd := mfderiv_comp z ((he.contMDiffOn_symm.contMDiffAt
      (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
      (hi.contMDiffAt.mdifferentiableAt (by simp))
    change Function.Bijective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) (e.symm ∘ (Subtype.val : B → F)) z)
    rw [hd]
    exact (bijective_mfderiv_of_symm (e := e.symm) he.contMDiffOn_symm he.contMDiffOn hz).comp
      (hi.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hv (z : B) : Manifold.Orientation.IsOrientationPreservingAt (surfaceOrientation F B hF)
      (surfaceOrientation F F hF) (Subtype.val : B → F) z :=
    isOrientationPreservingAt_of_bijective hF hF
      ((contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) z)
      (((isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := F) B z).mfderivToContinuousLinearEquiv
        (by simp)).bijective)
  have hjr : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, E) j := (contMDiff_real hjm).mdifferentiable (by simp)
  rw [← hj.integralTopForm_mpullback_of_isOrientationPreservingAt hp hs,
    ← mpullback_comp hjr (hf.mdifferentiable (by simp)), hjc,
    mpullback_comp ((contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp))
      ((contMDiff_inverse (n := 4)).mdifferentiable (by simp)), hηθ]
  refine B.isOpenEmbedding'.integralTopForm_mpullback_of_isOrientationPreservingAt hv ?_
  rw [Subtype.range_coe]
  exact hθ.trans hKb

end Integral

end ComplexGeometry.SphereCollapse
