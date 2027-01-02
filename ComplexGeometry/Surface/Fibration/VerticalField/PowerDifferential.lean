module

import ComplexGeometry.Manifold.Product.ProductDifferential
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# Canceling the derivative of a power with a variable unit
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

theorem modelDifferential_mul_pow_succ {a v : X → ℂ} {x : X}
    (ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a x) (hv : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ v x)
    (n : ℕ) (w : E) :
    modelDifferential E ℂ (fun y ↦ a y * v y ^ (n + 1)) x w =
      v x ^ n * (((n : ℂ) + 1) * a x * modelDifferential E ℂ v x w +
        v x * modelDifferential E ℂ a x w) := by
  induction n with
  | zero =>
    simpa using! modelDifferential_mul ha hv w
  | succ n ih =>
    let f := fun y ↦ a y * v y ^ (n + 1)
    have hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x := ha.mul (hv.pow _)
    have he : (fun y ↦ a y * v y ^ (n + 1 + 1)) = f * v := by
      funext y
      simp only [f,Pi.mul_apply,pow_succ,mul_assoc]
    rw [he,modelDifferential_mul hf hv]
    unfold f
    rw [ih,pow_succ,Nat.cast_succ]
    ring

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem chartDifferential_mul_pow_succ {a v t : X → ℂ} {x y : X}
    (hy : y ∈ (chartAt E x).source)
    (ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a y) (hv : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ v y)
    (n : ℕ) (ht : t =ᶠ[𝓝 y] fun z ↦ a z * v z ^ (n + 1)) :
    chartDifferential E ℂ t x y =
      (v y ^ n) • ((((n : ℂ) + 1) * a y) • chartDifferential E ℂ v x y +
        v y • chartDifferential E ℂ a x y) := by
  apply LinearMap.ext
  intro w
  simp only [LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,chartDifferential_scalar hy]
  have he := DFunLike.congr_fun (ht.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ)))
    ((preferredToChart hy).symm w)
  exact he.trans (modelDifferential_mul_pow_succ ha hv _ _)

end ComplexGeometry
