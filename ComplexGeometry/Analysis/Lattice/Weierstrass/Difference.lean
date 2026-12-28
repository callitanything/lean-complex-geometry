module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import ComplexGeometry.Analysis.Residue.OrderLimit

/-!
# The differential equation for a difference with common invariants
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

variable {P Q : PeriodPair}

private theorem scaled_difference {a b x y u v : ℂ} (h₁ : u ^ 2 = 4 * x ^ 3 - a * x - b)
    (h₂ : v ^ 2 = 4 * y ^ 3 - a * y - b) (hne : x - y ≠ 0) (z : ℂ) :
    z * ((u - v) / (x - y)) * (z ^ 3 * u + z ^ 3 * v) =
      4 * ((z ^ 2 * x) ^ 2 + z ^ 2 * x * (z ^ 2 * y) + (z ^ 2 * y) ^ 2) - a * z ^ 4 := by
  field_simp
  linear_combination z ^ 4 * (h₁ - h₂)

theorem scaled_logDeriv_weierstrassP_sub (h₂ : P.g₂ = Q.g₂) (h₃ : P.g₃ = Q.g₃)
    {z : ℂ} (hp : z ∉ P.lattice) (hq : z ∉ Q.lattice)
    (hne : P.weierstrassP z - Q.weierstrassP z ≠ 0) :
    z * logDeriv (fun t ↦ P.weierstrassP t - Q.weierstrassP t) z *
        (z ^ 3 * P.derivWeierstrassP z + z ^ 3 * Q.derivWeierstrassP z) =
      4 * ((z ^ 2 * P.weierstrassP z) ^ 2 +
        z ^ 2 * P.weierstrassP z * (z ^ 2 * Q.weierstrassP z) +
        (z ^ 2 * Q.weierstrassP z) ^ 2) - P.g₂ * z ^ 4 := by
  have hd₁ := (P.analyticOnNhd_weierstrassP z hp).differentiableAt
  have hd₂ := (Q.analyticOnNhd_weierstrassP z hq).differentiableAt
  rw [logDeriv_apply,deriv_fun_sub hd₁ hd₂,P.deriv_weierstrassP,Q.deriv_weierstrassP]
  apply scaled_difference (P.derivWeierstrassP_sq z hp) _ hne
  rw [h₂,h₃,Q.derivWeierstrassP_sq z hq]

end ComplexGeometry
