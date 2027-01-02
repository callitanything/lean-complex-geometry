module

import ComplexGeometry.Analysis.Lattice.Weierstrass.Difference
import ComplexGeometry.Analysis.Lattice.Weierstrass.Leading
import ComplexGeometry.Analysis.Lattice.Weierstrass.Poles
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import ComplexGeometry.Analysis.Residue.OrderLimit

/-!
# Uniqueness of the Weierstrass germ with given invariants
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

variable {P Q : PeriodPair}

private theorem impossible_order (n : ℕ) (a : ℂ)
    (he : (n : ℂ) * (-2 + -2) =
      4 * ((1 : ℂ) ^ 2 + 1 * 1 + 1 ^ 2) - a * 0 ^ 4) : False := by
  have hr := congrArg Complex.re he
  norm_num [Complex.mul_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- A nonzero analytic difference would have order minus three. -/
theorem weierstrassP_germ_of_invariants (h₂ : P.g₂ = Q.g₂) (h₃ : P.g₃ = Q.g₃) :
    P.weierstrassP =ᶠ[𝓝 0] Q.weierstrassP := by
  let H := fun z ↦ P.weierstrassP z - Q.weierstrassP z
  have ha : AnalyticAt ℂ H 0 := analyticAt_weierstrassP_sub P Q
  by_cases hn : analyticOrderAt H 0 = ⊤
  · exact (analyticOrderAt_eq_top.mp hn).mono fun z hz ↦ sub_eq_zero.mp hz
  have hH : ∀ᶠ z in 𝓝[≠] (0 : ℂ), H z ≠ 0 :=
    ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h ↦ hn (analyticOrderAt_eq_top.mpr h))
  have ht := tendsto_sub_mul_logDeriv ha hn
  simp only [sub_zero] at ht
  have hL := ht.mul ((tendsto_cube_mul_derivWeierstrassP P).add
    (tendsto_cube_mul_derivWeierstrassP Q))
  have hx := tendsto_sq_mul_weierstrassP P
  have hy := tendsto_sq_mul_weierstrassP Q
  have hz : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := nhdsWithin_le_nhds
  have hR := ((((hx.pow 2).add (hx.mul hy)).add (hy.pow 2)).const_mul 4).sub
    ((hz.pow 4).const_mul P.g₂)
  exfalso
  refine impossible_order _ _ (tendsto_nhds_unique (hL.congr' ?_) hR)
  filter_upwards [eventually_notMem_lattice P 0,eventually_notMem_lattice Q 0,hH] with z hp hq hn'
  exact scaled_logDeriv_weierstrassP_sub h₂ h₃ hp hq hn'

theorem lattice_eq_of_invariants (h₂ : P.g₂ = Q.g₂) (h₃ : P.g₃ = Q.g₃) :
    P.lattice = Q.lattice :=
  lattice_eq_of_weierstrassP_germ
    ((weierstrassP_germ_of_invariants h₂ h₃).filter_mono nhdsWithin_le_nhds)

end ComplexGeometry
