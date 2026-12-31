module
public import ComplexGeometry.Fibration.BaseChange.PowerChartBranches
public import ComplexGeometry.Manifold.Product.ProductDifferential

/-! # Submersive branches in power charts -/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open TauCeti.RiemannSurface

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} {q : D → B} {b : B} {A : FiberPowerCharts q b} {U : Opens X} {m : ℕ}
  (H : FiberLiftPowerData E p A U m)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
/-- A regular power coordinate makes each local lift branch a submersion. -/
theorem FiberLiftPowerData.branch_surjective_mfderiv (x : U)
    (i : ↥(q ⁻¹' {b})) (ζ : {z : ℂ // z ^ m = 1})
    (hd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) H.coordinate x)) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (H.branch i ζ) x) := by
  have hm : 0 < m := (H.order i) ▸ A.pos i
  have hζ : ζ.val ≠ 0 := by
    intro h
    have he := ζ.property
    rw [h,zero_pow hm.ne'] at he
    exact zero_ne_one he
  have he : A.chart i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ∞ D := by
    rw [← IsManifold.maximalAtlas_eq_of_ne_zero (m := 1) (n := ∞) (by simp) (by simp)]
    exact A.compatible i
  let d : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) D ℂ ∞ :=
    { toPartialEquiv := (A.chart i).toPartialEquiv
      open_source := (A.chart i).open_source
      open_target := (A.chart i).open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }
  have hdif := d.symm.isLocalDiffeomorphAt _ _ _ (H.branch_target i ζ x)
  have hmul : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (fun y : U ↦ ζ.val * H.coordinate y) x) := by
    change Surjective (modelDifferential E ℂ (fun y : U ↦ ζ.val * H.coordinate y) x)
    change Surjective (modelDifferential E ℂ H.coordinate x) at hd
    intro z
    obtain ⟨v,hv⟩ := hd (z / ζ.val)
    refine ⟨v,?_⟩
    have hc : modelDifferential E ℂ (fun _ : U ↦ ζ.val) x v = 0 := by
      change (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (fun _ : U ↦ ζ.val) x) v = 0
      rw [mfderiv_const]
      rfl
    rw [show (fun y : U ↦ ζ.val * H.coordinate y) = (fun _ ↦ ζ.val) * H.coordinate from rfl,
      modelDifferential_mul contMDiffAt_const (H.regular x), hc, mul_zero, add_zero, hv]
    exact mul_div_cancel₀ z hζ
  have hcomp : mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (H.branch i ζ) x =
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm (ζ.val * H.coordinate x)).comp
        (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (fun y : U ↦ ζ.val * H.coordinate y) x) := by
    have heq : H.branch i ζ = d.symm ∘ (fun y : U ↦ ζ.val * H.coordinate y) := by
      funext y
      exact H.branch_apply i ζ y
    rw [heq]
    exact mfderiv_comp x (hdif.contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiffAt_const.mul (H.regular x)).mdifferentiableAt (by simp))
  rw [hcomp]
  exact (hdif.mfderivToContinuousLinearEquiv (by simp)).surjective.comp hmul
end ComplexGeometry
