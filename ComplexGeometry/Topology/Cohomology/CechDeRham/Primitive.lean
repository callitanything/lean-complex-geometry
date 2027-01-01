module

public import ComplexGeometry.Topology.Cohomology.CechDeRham.LocalData
public import ComplexGeometry.Manifold.OneForm.Integral.SmoothEdge
public import ComplexGeometry.Manifold.OneForm.Cohomology.SmoothFormComparison

/-!
# Primitives given by integrals along smooth paths

A function whose differences at the ends of smooth paths are the integrals of a closed one-form is
smooth, and its derivative is the form. This applies to the functions that compare primitives of a
closed two-form on the members of a cover.
-/

@[expose] public section
noncomputable section
namespace ComplexGeometry.Singular
open CategoryTheory Simplicial SSet TauCeti TopologicalSpace Opposite Set Filter
open scoped Manifold ContDiff Topology

variable {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N]

/-- The end and the start of the simplex of a curve. -/
theorem oppositeVertex_curveSimplex {f : ℝ → N} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ f) :
    oppositeVertex (curveSimplex hf) 0 = f 1 ∧ oppositeVertex (curveSimplex hf) 1 = f 0 := by
  have hv (σ : (singularSet N) _⦋0⦌) : (TopCat.of N).toSSetObj₀Equiv σ = vertexEquiv N σ := by
    obtain ⟨x, rfl⟩ := (vertexEquiv N).symm.surjective σ
    rw [Equiv.apply_symm_apply, TopCat.toSSetObj₀Equiv_apply]
    rfl
  have he (σ : SmoothSimplex 𝓘(ℝ, E) N 0) :
      SmoothSimplex.equiv₀ 𝓘(ℝ, E) N σ = vertexEquiv N σ.val := by
    obtain ⟨x, rfl⟩ := (SmoothSimplex.equiv₀ 𝓘(ℝ, E) N).symm.surjective σ
    rw [Equiv.apply_symm_apply, ← hv]
    exact (((TopCat.of N).toSSetObj₀Equiv.apply_symm_apply x).symm.trans
      (congrArg _ (SmoothSimplex.coe_equiv₀_symm x).symm))
  constructor
  · refine (he _).trans ((vertexEquiv_face_zero N _).trans ?_)
    refine (DFunLike.congr_fun ((edgeEquiv N).apply_symm_apply (curveEdge hf.continuous))
      1).trans ?_
    rfl
  · refine (he _).trans ((vertexEquiv_face_one N _).trans ?_)
    refine (DFunLike.congr_fun ((edgeEquiv N).apply_symm_apply (curveEdge hf.continuous))
      0).trans ?_
    rfl

variable [IsManifold 𝓘(ℝ, E) ∞ N]

/-- Near every point the points are joined to it by smooth curves in a given neighborhood. -/
theorem eventually_exists_curve {x : N} {U : Set N} (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ f : ℝ → N, ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ f ∧ f 0 = x ∧ f 1 = y ∧ ∀ t, f t ∈ U := by
  let c := chartAt E x
  have hs : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c x) := by
    refine inter_mem (c.open_target.mem_nhds (mem_chart_target E x)) ?_
    refine (c.continuousAt_symm (mem_chart_target E x)).preimage_mem_nhds ?_
    rwa [c.left_inv (mem_chart_source E x)]
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hs
  have hc : ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ c y ∈ Metric.ball (c x) r :=
    Filter.Eventually.and (c.open_source.mem_nhds (mem_chart_source E x))
      ((c.continuousAt (mem_chart_source E x)).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  filter_upwards [hc] with y hy
  let g (t : ℝ) : E := c x + Real.smoothTransition t • (c y - c x)
  have hg (t : ℝ) : g t ∈ Metric.ball (c x) r := by
    have h₁ : ‖c y - c x‖ < r := by simpa [dist_eq_norm] using hy.2
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans_lt h₁
  have hd : ContDiff ℝ ∞ g :=
    contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  refine ⟨fun t ↦ c.symm (g t), ?_, ?_, ?_, fun t ↦ (hb (hg t)).2⟩
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := x)).comp_contMDiff hd.contMDiff
      fun t ↦ (hb (hg t)).1
  · simp only [g, Real.smoothTransition.zero, zero_smul, add_zero]
    exact c.left_inv (mem_chart_source E x)
  · simp only [g, Real.smoothTransition.one, one_smul, add_sub_cancel]
    exact c.left_inv hy.1

variable [FiniteDimensional ℝ E] [T2Space N]

omit [FiniteDimensional ℝ E] [T2Space N] in
/-- The integral of `dg` along a curve. -/
theorem integral_curve_of_primitive {f : ℝ → N} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ f)
    (g : SmoothForm 𝓘(ℝ, E) N ℝ 0) : (curveSimplex hf).integral (mextDerivₗ 𝓘(ℝ, E) 0 g).val =
      g.val (f 1) 0 - g.val (f 0) 0 := by
  let s := curveSimplex hf
  have hv (j : Fin 2) : SmoothSimplex.integral ((smoothSingularSubcomplex 𝓘(ℝ, E) N : SSet).δ j s)
      g.val = g.val (oppositeVertex s j) 0 := by
    have h := SmoothSimplex.integral_ofFunction (I := 𝓘(ℝ, E))
      ((smoothSingularSubcomplex 𝓘(ℝ, E) N : SSet).δ j s) (fun x ↦ g.val x 0)
    rw [← RoughForm.eq_ofFunction g.val, ← SmoothSimplex.equiv₀_apply] at h
    exact h
  have h := faceSum_integral_eq g s
  rw [← h, faceSum_one, hv 0, hv 1, (oppositeVertex_curveSimplex hf).1,
    (oppositeVertex_curveSimplex hf).2]

/-- A function whose differences along smooth paths are the integrals of a closed one-form is a
primitive of the form. -/
theorem hasPrimitiveAt_of_integral (β : closedForms 𝓘(ℝ, E) N 1) {h : N → ℝ}
    (hh : ∀ s : SmoothSimplex 𝓘(ℝ, E) N 1,
      s.integral β.val.val = h (oppositeVertex s 0) - h (oppositeVertex s 1))
    (x : N) : (RealOneForm.ofRoughForm β.val.val).HasPrimitiveAt h x := by
  let α := RealOneForm.ofRoughForm β.val.val
  obtain ⟨u, hu⟩ := RealOneForm.locallyExact_ofRoughForm β.val.isSmoothForm
    ((mem_closedForms _ _).mp β.property) x
  have hs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ u {y | ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ u y} :=
    fun y hy ↦ ContMDiffAt.contMDiffWithinAt hy
  obtain ⟨g, hg⟩ := hs.exists_contMDiffMap_eventuallyEq (hu.mono fun y hy ↦ hy.1)
  have hd : ∀ᶠ y in 𝓝 x,
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (I := 𝓘(ℝ, E)) g)).val y = β.val.val y := by
    filter_upwards [eventually_eventually_nhds.mpr hg, hu] with y hy hy'
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
      RealOneForm.mvfderiv_congr E (show (g : N → ℝ) =ᶠ[𝓝 y] u from hy), hy'.2]
    exact congrFun (RealOneForm.toRoughForm_ofRoughForm β.val.val) y
  have hc : ∀ᶠ y in 𝓝 x, h y = (h x - g x) + g y := by
    filter_upwards [eventually_exists_curve (E := E) hd] with y ⟨f, hf, h₀, h₁, hU⟩
    have e₁ := hh (curveSimplex hf)
    have e₂ := integral_curve_of_primitive hf (SmoothForm.ofFunction (I := 𝓘(ℝ, E)) g)
    have e₃ : (curveSimplex hf).integral β.val.val =
        (curveSimplex hf).integral (mextDerivₗ 𝓘(ℝ, E) 0
          (SmoothForm.ofFunction (I := 𝓘(ℝ, E)) g)).val := by
      have hi (φ : RoughForm 𝓘(ℝ, E) N ℝ 1) : (curveSimplex hf).integral φ =
          ∫ t in (0 : ℝ)..1, (RealOneForm.ofRoughForm φ).coeff f t 1 := by
        rw [← integral_curveSimplex, RealOneForm.toRoughForm_ofRoughForm]
      rw [hi, hi]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hv : RealOneForm.ofRoughForm β.val.val (f t) = RealOneForm.ofRoughForm
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (I := 𝓘(ℝ, E)) g)).val (f t) :=
        congrArg (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) (f t)) ℝ
          (0 : Fin 1)).symm (hU t).symm
      exact DFunLike.congr_fun hv (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) f t 1)
    rw [(oppositeVertex_curveSimplex hf).1, (oppositeVertex_curveSimplex hf).2, e₃, e₂,
      h₀, h₁] at e₁
    have : IsManifold 𝓘(ℝ, E) 1 N := .of_le (n := ∞) (by simp)
    have e₄ (z : N) : (SmoothForm.ofFunction (I := 𝓘(ℝ, E)) g).val z 0 = g z := by
      rw [SmoothForm.coe_ofFunction]
      simp
    rw [e₄, e₄] at e₁
    linarith
  have hp : α.HasPrimitiveAt (fun y ↦ (h x - g x) + g y) x := by
    refine RealOneForm.HasPrimitiveAt.const_add ?_ _
    exact hu.congr (hg.symm)
  exact hp.congr (hc.mono fun y hy ↦ hy.symm)

section Transition

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem mpullback_subtypeVal_apply {k : ℕ} {U : Opens M} (ψ : SmoothForm 𝓘(ℝ, E) M ℝ k) (z : U)
    (v : Fin k → E) : (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ψ).val z v =
      ψ.val z.val v := by
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  exact congrArg (ψ.val z.val) (funext fun i ↦ Manifold.mfderiv_subtype_val_apply z (v i))

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem mpullback_opensInclusion_apply {k : ℕ} {V U : Opens M} (h : V ≤ U)
    (ψ : SmoothForm 𝓘(ℝ, E) U ℝ k) (z : V)
    (v : Fin k → E) : (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) ψ).val z v =
      ψ.val (Opens.inclusion h z) v := by
  rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply]
  rfl

/-- At a point of an intersection of two open subsets, a function whose differences at the ends of
smooth paths are the integrals of the difference of two primitives is smooth, and its derivative is
this difference. -/
theorem transition_deriv {U U' : Opens M} (σ : SmoothForm 𝓘(ℝ, E) M ℝ 2)
    (α : SmoothForm 𝓘(ℝ, E) U ℝ 1) (α' : SmoothForm 𝓘(ℝ, E) U' ℝ 1)
    (hα : SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ =
      mextDerivₗ 𝓘(ℝ, E) 1 α)
    (hα' : SmoothForm.mpullback (Subtype.val : U' → M) contMDiff_subtypeVal σ =
      mextDerivₗ 𝓘(ℝ, E) 1 α') (f : M → ℝ)
    (hf : ∀ s : SmoothSimplex 𝓘(ℝ, E) (U ⊓ U' : Opens M) 1,
      s.integral (SmoothForm.mpullback (Opens.inclusion inf_le_right) (contMDiff_inclusion _) α' -
        SmoothForm.mpullback (Opens.inclusion inf_le_left) (contMDiff_inclusion _) α).val =
          f (oppositeVertex (N := (U ⊓ U' : Opens M)) s 0) -
            f (oppositeVertex (N := (U ⊓ U' : Opens M)) s 1))
    {x : M} (hx : x ∈ U) (hx' : x ∈ U') : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ f x ∧
      ∀ v : E, mvfderiv 𝓘(ℝ, E) f x v = α'.val ⟨x, hx'⟩ ![v] - α.val ⟨x, hx⟩ ![v] := by
  let N : Opens M := U ⊓ U'
  let β : closedForms 𝓘(ℝ, E) N 1 :=
    ⟨SmoothForm.mpullback (Opens.inclusion inf_le_right) (contMDiff_inclusion _) α' -
      SmoothForm.mpullback (Opens.inclusion inf_le_left) (contMDiff_inclusion _) α, by
      rw [mem_closedForms_iff_mextDerivₗ_eq_zero, map_sub, SmoothForm.mextDerivₗ_mpullback,
        SmoothForm.mextDerivₗ_mpullback, ← hα, ← hα', sub_eq_zero]
      exact (LinearMap.congr_fun (SmoothForm.mpullback_comp (Opens.inclusion inf_le_right)
        (Subtype.val : U' → M) (contMDiff_inclusion _) contMDiff_subtypeVal) σ).symm.trans
          (LinearMap.congr_fun (SmoothForm.mpullback_comp (Opens.inclusion inf_le_left)
            (Subtype.val : U → M) (contMDiff_inclusion _) contMDiff_subtypeVal) σ)⟩
  have hp := hasPrimitiveAt_of_integral β (h := fun y : N ↦ f y) hf ⟨x, hx, hx'⟩
  have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ f x := contMDiffAt_subtype_iff.mp hp.smooth
  refine ⟨hs, fun v ↦ ?_⟩
  have h₁ := DFunLike.congr_fun (mfderiv_comp (⟨x, hx, hx'⟩ : N) (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
    (I'' := 𝓘(ℝ)) (g := f) (f := (Subtype.val : N → M)) (hs.mdifferentiableAt (by simp))
    ((contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) _)) v
  have h₂ : mvfderiv 𝓘(ℝ, E) (fun y : N ↦ f y) ⟨x, hx, hx'⟩ v = mvfderiv 𝓘(ℝ, E) f x v :=
    h₁.trans (congrArg (mvfderiv 𝓘(ℝ, E) f x)
      (Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E)) (⟨x, hx, hx'⟩ : N) v))
  rw [← h₂, hp.deriv]
  have h₃ : RealOneForm.ofRoughForm β.val.val ⟨x, hx, hx'⟩ v = β.val.val ⟨x, hx, hx'⟩ ![v] := by
    conv_rhs => rw [← RealOneForm.toRoughForm_ofRoughForm β.val.val]
    rfl
  rw [h₃]
  refine Eq.trans ?_ (congrArg₂ (· - ·)
    (mpullback_opensInclusion_apply (V := N) inf_le_right α' ⟨x, hx, hx'⟩ ![v])
    (mpullback_opensInclusion_apply (V := N) inf_le_left α ⟨x, hx, hx'⟩ ![v]))
  rfl

end Transition

end ComplexGeometry.Singular
