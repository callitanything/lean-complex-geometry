module

public import ANNS.ChapterIII.TopCoefficient
public import ANNS.ChapterIII.LocalFormSmooth
public import ANNS.ChapterIII.AnalyticSubstitution
public import ANNS.ChapterIII.HolomorphicWords
public import ANNS.ChapterIII.ComplexOrientation

/-!
# Densities of forms in one variable

For a form `g dw` of type `(1,0)` in one variable the operator `∂̄` gives
`(∂g/∂w̄) dw̄ ∧ dw`, with `dw̄` on the left. Its coefficient for the positive volume
`i dw ∧ dw̄ = 2 dx ∧ dy` is `i ∂g/∂w̄`.
-/

@[expose] public noncomputable section

open ANNS.ChapterIII
open Complex ComplexTangent TopologicalSpace Set TensorProduct
open Bidegree OneOne Bidegree.WithFrame
open scoped ContDiff Topology

namespace ComplexGeometry.ANNSComparison.OneVariable

/-- The form `dw` in one variable. -/
abbrev dw : Alg 1 := basisGen .hol (0 : Fin 1)

theorem density_dw : density 1 (basisGen .anti (0 : Fin 1) * dw) = I := by
  have hv : volume 1 = I • (dw * basisGen .anti (0 : Fin 1)) := by
    have h := omega_prod (1 : Matrix (Fin 1) (Fin 1) ℂ)
    rw [Matrix.det_one,one_smul] at h
    rw [← h,List.ofFn_succ,List.ofFn_zero,List.prod_singleton,omegaRow]
    congr 3
    funext i
    rw [Subsingleton.elim i 0]
    simp [Matrix.row]
  have hs : basisGen .anti (0 : Fin 1) * dw = -(dw * basisGen .anti (0 : Fin 1)) :=
    eq_neg_of_add_eq_zero_left (gen_swap .anti .hol _ _)
  have h := density_volume 1
  rw [hv,map_smul,smul_eq_mul] at h
  rw [hs,map_neg]
  linear_combination I * h - (density 1 (dw * basisGen .anti (0 : Fin 1))) * I_mul_I

/-- A form of type `(1,0)` with the given coordinate. -/
theorem fromCoordinates_one (u : H (Nat.choose 1 1)) (i : Fin (Nat.choose 1 1)) :
    fromCoordinates 1 1 u = u i • dw := by
  have hs : Subsingleton (Fin (Nat.choose 1 1)) := by
    rw [Nat.choose_self]
    infer_instance
  let a : Fin 1 → H 1 := fun _ ↦ Pi.single 0 1
  have hp : ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Exterior.pack 1 1 (exteriorPower.ιMulti ℂ 1 a) = fun _ ↦ 1 := by
    funext j
    rw [ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Exterior.pack_apply,Matrix.det_fin_one]
    exact (congrArg (Pi.single (0 : Fin 1) (1 : ℂ) : Fin 1 → ℂ) (Subsingleton.elim _ 0)).trans
      (Pi.single_eq_same _ _)
  have hu : u = u i • fun _ ↦ (1 : ℂ) := by
    funext j
    rw [Subsingleton.elim j i]
    simp
  have h₁ : fromCoordinates 1 1 (fun _ ↦ 1) = dw := by
    change includeHol 1 1 ((ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Exterior.pack 1 1).symm _) = _
    rw [← hp,LinearEquiv.symm_apply_apply,includeHol_pure]
    have hw := word_succ .hol (Pi.single (0 : Fin 1) 1 : H 1) (0 : Fin 0 → H 1)
    rw [word_zero,mul_one] at hw
    refine Eq.trans (congrArg (word .hol) ?_) hw
    funext j
    rw [Subsingleton.elim j 0]
    rfl
  conv_lhs => rw [hu]
  rw [map_smul,h₁]

variable {Ω : Opens (H 1)}

/-- The operator `∂̄` on a form with coefficient `g`, with `dw̄` on the left. -/
theorem evaluate_onForms (v : Local Ω) (g : H 1 → ℂ)
    (hv : ∀ z ∈ Ω, Bidegree.evaluate Ω z v = g z • dw) {z : H 1} (hz : z ∈ Ω) :
    Bidegree.evaluate Ω z (onForms Ω .anti v) =
      Wirtinger.Db g z (e 0) • (basisGen .anti (0 : Fin 1) * dw) := by
  -- a linear form with value one on `dw`
  obtain ⟨T,hT⟩ : ∃ T : Alg 1 →ₗ[ℂ] ℂ, T dw = 1 := by
    refine ⟨(-I) • (density 1).comp (LinearMap.mulLeft ℂ (basisGen .anti (0 : Fin 1))),?_⟩
    change -I * density 1 (basisGen .anti (0 : Fin 1) * dw) = 1
    rw [density_dw,neg_mul,I_mul_I,neg_neg]
  let f : Scalar Ω := ofSmooth (T ∘ fun z ↦ Bidegree.evaluate Ω z v) (smooth_coordinate v T)
  have hf {z : H 1} (hz : z ∈ Ω) : f.val =ᶠ[𝓝 z] g := by
    filter_upwards [Ω.isOpen.eventually_mem hz] with y hy
    refine ((ofSmooth_eq _ _ hy).eq_of_nhds).trans ?_
    change T (Bidegree.evaluate Ω y v) = g y
    rw [hv y hy,map_smul,hT,smul_eq_mul,mul_one]
  have he : v = f ⊗ₜ[ℂ] dw := evaluate_ext fun y hy ↦ by
    rw [hv y hy,evaluate_basic,(hf hy).eq_of_nhds]
  have hd : onForms Ω .anti (f ⊗ₜ[ℂ] dw) =
      (partialOp (direction Ω) .anti 0 f) ⊗ₜ[ℂ] (basisGen .anti (0 : Fin 1) * dw) := by
    refine (derive_simple _ _ _ _).trans ?_
    exact Fin.sum_univ_one _
  rw [he,hd,evaluate_basic,partial_anti 0 f hz]
  unfold Wirtinger.Db
  rw [(hf hz).fderiv_eq]

/-- The density of the image of a form under `∂̄`. -/
theorem density_onForms (v : Local Ω) (g : H 1 → ℂ)
    (hv : ∀ z ∈ Ω, Bidegree.evaluate Ω z v = g z • dw) {z : H 1} (hz : z ∈ Ω) :
    density 1 (Bidegree.evaluate Ω z (onForms Ω .anti v)) = I * Wirtinger.Db g z (e 0) := by
  rw [evaluate_onForms v g hv hz,map_smul,density_dw,smul_eq_mul,mul_comm]

end ComplexGeometry.ANNSComparison.OneVariable
