module

public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Extension of smooth forms by zero
-/

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open TauCeti TopologicalSpace Filter Set
open scoped Manifold ContDiff Topology

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {k : ℕ}

/-- A smooth form on an open subset which vanishes near the points outside the subset extends by
zero to a smooth form on the manifold. -/
theorem exists_form_extend_zero {U : Opens M} (α : SmoothForm 𝓘(ℝ, E) U ℝ k)
    (h : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, α.val ⟨y, hy⟩ = 0) :
    ∃ B : SmoothForm 𝓘(ℝ, E) M ℝ k,
      (∀ (y : M) (hy : y ∈ U) (v : Fin k → E), B.val y v = α.val ⟨y, hy⟩ v) ∧
        ∀ y ∉ U, B.val y = 0 := by
  have hs : IsSmoothForm 𝓘(ℝ, E) ∞ (RoughForm.extendByZero (⊤ : Opens M) α.val) := by
    refine α.isSmoothForm.extendByZero le_top fun x hx ↦ ?_
    filter_upwards [continuous_subtypeVal.continuousAt.eventually (h x hx)] with y hy
    by_cases hyU : (y : M) ∈ U
    · exact (RoughForm.extendByZero_apply_of_mem α.val hyU).trans (hy hyU)
    · exact RoughForm.extendByZero_apply_of_notMem _ hyU
  let B₀ : SmoothForm 𝓘(ℝ, E) (⊤ : Opens M) ℝ k := ⟨_, hs.mem_smoothBundleForms⟩
  let d := Diffeomorph.ofTop (I := 𝓘(ℝ, E)) (n := ∞) (⊤ : Opens M) rfl
  let j : M → (⊤ : Opens M) := fun y ↦ ⟨y, trivial⟩
  have hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j := by
    have he : j = d.symm := funext fun y ↦ Subtype.ext (Diffeomorph.coe_ofTop_symm_apply y).symm
    rw [he]
    exact d.symm.contMDiff
  have hd (y : M) (w : TangentSpace 𝓘(ℝ, E) y) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) j y w = w := by
    have h := mfderiv_comp y (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
      (g := (Subtype.val : (⊤ : Opens M) → M)) (f := j)
      ((contMDiff_subtypeVal (n := ∞)).mdifferentiable (by simp) _)
      (hj.mdifferentiable (by simp) y)
    have he : (Subtype.val : (⊤ : Opens M) → M) ∘ j = id := funext fun z ↦ rfl
    rw [he, mfderiv_id] at h
    have h₁ := (DFunLike.congr_fun h w).symm
    exact (Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E)) (j y) _).symm.trans h₁
  have hB (y : M) (v : Fin k → E) :
      (SmoothForm.mpullback j hj B₀).val y v = B₀.val (j y) v := by
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    exact congrArg (B₀.val (j y)) (funext fun i ↦ hd y (v i))
  refine ⟨SmoothForm.mpullback j hj B₀, fun y hy v ↦ (hB y v).trans ?_, fun y hy ↦ ?_⟩
  · exact DFunLike.congr_fun (RoughForm.extendByZero_apply_of_mem (x := j y) α.val hy) v
  · ext v
    exact (hB y v).trans
      (DFunLike.congr_fun (RoughForm.extendByZero_apply_of_notMem (x := j y) α.val hy) v)

end ComplexGeometry
