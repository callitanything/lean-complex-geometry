module

import ComplexGeometry.Analysis.Lattice.Sum.PeriodNormComparison
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.FDeriv.Pow
public import ComplexGeometry.Analysis.Lattice.Sum.InversePowers
import ComplexGeometry.Algebra.Lattice.Complex.CenteredPeriodSquare
import ComplexGeometry.Analysis.Lattice.Sum.SquareLatticeSum

/-!
# Holomorphic dependence of the lattice sum in a local basis
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry



theorem analyticAt_latticeSum {L : ℂ → Submodule ℤ ℂ} {u v : ℂ → ℂ} {b : ℂ} {k : ℕ}
    (hk : 2 < k) (h : ∀ᶠ c in 𝓝 b, DifferentiableAt ℂ u c ∧ DifferentiableAt ℂ v c ∧
      LinearIndependent ℝ ![u c,v c] ∧ L c = Submodule.span ℤ {u c,v c}) :
    AnalyticAt ℂ (fun c ↦ latticeSum (L c) k) b := by
  obtain ⟨hu,hv,hi,_⟩ := h.self_of_nhds
  have hn := eventually_norm_periodMap_le hu.continuousAt hv.continuousAt hi
  obtain ⟨W,hW,ho,hb⟩ := _root_.mem_nhds_iff.mp (h.and hn)
  let P : PeriodPair := ⟨u b,v b,hi⟩
  let f (z : ℤ × ℤ) (c : ℂ) := ((z.1 * u c + z.2 * v c) ^ k)⁻¹
  have he (c : ℂ) (hc : c ∈ W) : latticeSum (L c) k = ∑' z, f z c := by
    let Q : PeriodPair := ⟨u c,v c,(hW hc).1.2.2.1⟩
    rw [show L c = Q.lattice from (hW hc).1.2.2.2]
    exact latticeSum_pair Q k
  have hd (z : ℤ × ℤ) : DifferentiableOn ℂ (f z) W := by
    by_cases hz : z = 0
    · simpa only [hz,f,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,zero_mul,add_zero] using
        (differentiableOn_const (𝕜 := ℂ) (c := ((0 : ℂ) ^ k)⁻¹) (s := W))
    intro c hc
    obtain ⟨h₁,h₂,h₃,_⟩ := (hW hc).1
    have hne := mt (pair_linear_comb_eq_zero (z := z) h₃).mp hz
    have hd := (h₁.const_mul (z.1 : ℂ)).add (h₂.const_mul (z.2 : ℂ))
    exact ((hd.pow k).inv (pow_ne_zero _ hne)).differentiableWithinAt
  have ht := Complex.differentiableOn_tsum_of_summable_norm
    ((summable_pair_norm P hk).mul_left (2 ^ k)) hd ho
  have hm : DifferentiableOn ℂ (fun c ↦ ∑' z, f z c) W := by
    apply ht
    intro z c hc
    have hc' := (hW hc).2 ((z.1 : ℝ),(z.2 : ℝ))
    rw [periodMap_int,periodMap_int] at hc'
    refine norm_inverse_power_le (by norm_num) hc' ?_ k
    exact fun h₀ ↦ (pair_linear_comb_eq_zero (z := z) (hW hc).1.2.2.1).mpr
      ((pair_linear_comb_eq_zero hi).mp h₀)
  exact (hm.congr he).analyticAt (ho.mem_nhds hb)

end ComplexGeometry
