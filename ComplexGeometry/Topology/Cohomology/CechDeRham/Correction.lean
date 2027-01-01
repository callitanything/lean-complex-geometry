module

public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.LocalDelBar
public import ComplexGeometry.Manifold.Hermitian.DelDelBar
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# Functions that correct a one-form

Forms on an open subset agree near a point with forms on the manifold. If the component of type
`(0, 2)` of `dB` vanishes near a point, then `dG - B` is complex linear near the point for a smooth
function `G`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.Singular
open TauCeti TopologicalSpace Filter Set
open scoped Manifold ContDiff Topology

section Extension

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {k : ℕ}

/-- A smooth form on an open subset agrees near a given point with a smooth form on the
manifold. -/
theorem exists_form_eq_near {U : Opens M} (α : SmoothForm 𝓘(ℝ, E) U ℝ k) {x : M} (hx : x ∈ U) :
    ∃ B : SmoothForm 𝓘(ℝ, E) M ℝ k, ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ U) (v : Fin k → E),
      B.val y v = α.val ⟨y, hy⟩ v := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.mp
    (U.isOpen.mem_nhds hx)
  let g : (⊤ : Opens M) → ℝ := fun y ↦ χ y.val
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g := χ.contMDiff.comp contMDiff_subtypeVal
  have hz (y : (⊤ : Opens M)) (hy : (y : M) ∉ U) : ∀ᶠ z in 𝓝 y, g z = 0 :=
    continuous_subtypeVal.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hy (hχ h))
  have hs := IsSmoothForm.extendByZero_smul (W := (⊤ : Opens M)) le_top α.isSmoothForm hg hz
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
  refine ⟨SmoothForm.mpullback j hj B₀, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy hyU v
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  have hv : (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) j y (v i)) = v := funext fun i ↦ hd y (v i)
  refine (congrArg (B₀.val (j y)) hv).trans ?_
  have hb : B₀.val (j y) = g (j y) • α.val ⟨y, hyU⟩ :=
    RoughForm.extendByZero_apply_of_mem (W := (⊤ : Opens M))
      (fun z : U ↦ g (Opens.inclusion le_top z) • α.val z) (x := j y) hyU
  rw [hb, show g (j y) = 1 from hy, one_smul]
  rfl

end Extension

section Correction

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

open scoped TauCeti.ComplexManifold

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

/-- If the `(0, 2)` part of `dB` vanishes near a point, for a one-form `B` with complex values, then
there is a smooth function `G` such that `dG - B` is complex linear near the point. -/
theorem exists_function_complexLinear (B : SmoothForm 𝓘(ℝ, E) M ℂ 1) {x : M}
    (h : ∀ᶠ y in 𝓝 x, ((J₀).typeProjection 0 2 (mextDerivₗ 𝓘(ℝ, E) 1 B)).val y = 0) :
    ∃ G : SmoothForm 𝓘(ℝ, E) M ℂ 0, ∀ᶠ y in 𝓝 x, ∀ v : E,
      (mextDerivₗ 𝓘(ℝ, E) 0 G - B).val y ![(Complex.I • v : E)] =
        Complex.I * (mextDerivₗ 𝓘(ℝ, E) 0 G - B).val y ![v] := by
  let β : FormComparison.typedForms E M 0 1 := ⟨(J₀).typeProjection 0 1 B,
    FormComparison.isOfType_typeProjection (E := E) (M := M) (k := 1) (p := 0) (q := 1) rfl B⟩
  have hβ : ∀ᶠ y in 𝓝 x, ((J₀).delBar β.val).val y = 0 := by
    have hd : (J₀).typeProjection 0 2 (mextDerivₗ 𝓘(ℝ, E) 1 B) = (J₀).delBar β.val := by
      have h₀ : (J₀).typeProjection 0 2 ((J₀).del B) = 0 :=
        LinearMap.congr_fun (FormComparison.linearMap_ext_typed
          (f := (J₀).typeProjection 0 2 ∘ₗ (J₀).del) (f' := 0)
          fun _ _ _ hφ ↦ (FormComparison.isOfType_del hφ).typeProjection_of_ne (by simp)) B
      rw [FormComparison.mextDerivₗ_eq_del_add_delBar, map_add, h₀, zero_add]
      exact delBar_component (p := 0) (q := 1) B
    rw [hd] at h
    exact h
  obtain ⟨u, hu⟩ := FormComparison.exists_delBar_eq_near β hβ
  refine ⟨u.val, ?_⟩
  let D : SmoothForm 𝓘(ℝ, E) M ℂ 1 := (J₀).del u.val - (J₀).typeProjection 1 0 B
  have hD : D.IsOfType J₀ 1 0 :=
    Submodule.sub_mem (FormComparison.typedForms E M 1 0) (FormComparison.isOfType_del u.property)
      (FormComparison.isOfType_typeProjection (E := E) (M := M) (k := 1) (p := 1) (q := 0) rfl B)
  have hB : B = (J₀).typeProjection 1 0 B + β.val := by
    have hs := FormComparison.sum_typeProjection B
    rw [show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl, Finset.sum_pair (by decide)] at hs
    exact hs.symm.trans (add_comm _ _)
  have he : mextDerivₗ 𝓘(ℝ, E) 0 u.val - B = D + ((J₀).delBar u.val - β.val) := by
    rw [FormComparison.mextDerivₗ_eq_del_add_delBar]
    conv_lhs => rw [hB]
    simp only [D]
    abel
  filter_upwards [hu] with y hy v
  have hv : (mextDerivₗ 𝓘(ℝ, E) 0 u.val - B).val y = D.val y := by
    rw [he]
    change D.val y + (((J₀).delBar u.val).val y - β.val.val y) = D.val y
    rw [hy, sub_self, add_zero]
  rw [hv]
  have hl := (SmoothForm.isOfType_iff_forall.mp hD).2 y
  have hl' := (ContinuousAlternatingMap.isOfType_iff.mp hl).2
  have h₁ := congrArg (fun ψ : E [⋀^Fin 1]→L[ℝ] ℂ ↦ ψ ![v]) hl'
  have hJ : (Complex.I • v : E) = (J₀).toEndomorphism y v :=
    (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) y v).symm
  rw [hJ]
  refine ((ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_one _ _ v).symm.trans
    h₁).trans ?_
  change (((1 : ℕ) : ℂ) - ((0 : ℕ) : ℂ)) * Complex.I * D.val y ![v] = _
  rw [Nat.cast_one, Nat.cast_zero, sub_zero, one_mul]

end Correction

end ComplexGeometry.Singular
