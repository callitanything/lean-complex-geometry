module

public import ComplexGeometry.Surface.Fibration.VerticalField.ReducedDifferential
import ComplexGeometry.Manifold.Product.ProductDifferential
import ComplexGeometry.Surface.Fibration.VerticalField.PowerDifferential

/-!
# Divisibility of the derivative by the repeated factors
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [DecidableEq J] (s : Finset J) (c : J → X → ℂ) (n : J → ℕ)

omit [DecidableEq J] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem prod_pow_succ_eq_mul_prod (y : X) :
    (∏ i ∈ s, c i y ^ (n i + 1)) =
      (∏ i ∈ s, c i y ^ n i) * ∏ i ∈ s, c i y := by
  simp only [pow_succ, Finset.prod_mul_distrib]

variable {s c} {x y : X}

/-- Exact divisibility, including at points of the zero locus. -/
theorem chartDifferential_reducedProduct (hy : y ∈ (chartAt E x).source)
    (h : ∀ i ∈ s, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (c i) y) :
    chartDifferential E ℂ (fun z ↦ ∏ i ∈ s, c i z ^ (n i + 1)) x y =
      (∏ i ∈ s, c i y ^ n i) • reducedProductDifferential s c n x y := by
  induction s using Finset.induction_on with
  | empty =>
    ext w
    simp only [Finset.prod_empty,reducedProductDifferential,Finset.sum_empty,
      one_smul,LinearMap.zero_apply,chartDifferential_scalar hy]
    exact DFunLike.congr_fun
      (hasMFDerivAt_const (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ)) 1 y).mfderiv _
  | @insert i s hi ih =>
    have hc := h i (Finset.mem_insert_self i s)
    have hs := fun j (hj : j ∈ s) ↦ h j (Finset.mem_insert_of_mem hj)
    let a := fun z ↦ ∏ j ∈ s, c j z ^ (n j + 1)
    have ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a y :=
      ContMDiffAt.prod fun j hj ↦ (hs j hj).pow _
    have ht : (fun z ↦ ∏ j ∈ insert i s, c j z ^ (n j + 1)) =ᶠ[𝓝 y]
        fun z ↦ a z * c i z ^ (n i + 1) := by
      filter_upwards [] with z
      rw [Finset.prod_insert hi,mul_comm]
    rw [chartDifferential_mul_pow_succ hy ha hc (n i) ht,Finset.prod_insert hi,
      reducedProductDifferential_insert n hi]
    unfold a
    rw [ih hs,prod_pow_succ_eq_mul_prod]
    ext w
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    ring

end ComplexGeometry
