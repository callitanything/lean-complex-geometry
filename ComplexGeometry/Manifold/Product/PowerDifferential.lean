module

import ComplexGeometry.Manifold.Product.ProductDifferential
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# A power rule without choosing a logarithm
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {f : M → ℂ}

theorem modelDifferential_pow_scaled
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (n : ℕ) (v : E) :
    f x * modelDifferential E ℂ (fun y ↦ f y ^ n) x v =
      n * f x ^ n * modelDifferential E ℂ f x v := by
  induction n with
  | zero =>
    have he : modelDifferential E ℂ (fun _ : M ↦ (1 : ℂ)) x v = 0 :=
      DFunLike.congr_fun (hasMFDerivAt_const (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ)) 1 x).mfderiv v
    simp only [pow_zero,he,mul_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    let g := fun y ↦ f y ^ n
    have hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x := hf.pow n
    rw [show (fun y ↦ f y ^ (n + 1)) = g * f from funext fun y ↦ pow_succ (f y) n,
      modelDifferential_mul hg hf,pow_succ,Nat.cast_succ]
    unfold g
    linear_combination f x * ih

end ComplexGeometry
