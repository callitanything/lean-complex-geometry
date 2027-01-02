module

import ComplexGeometry.Analysis.PowerResidue.PowerResidueUnit
public import ComplexGeometry.Analysis.PowerResidue.Basic
import ComplexGeometry.Analysis.PowerResidue.PowerResidueIntegral
import ComplexGeometry.Analysis.PowerResidue.PowerResidueLinear

/-!
# The central quotient and continuation of residue identities
-/

@[expose] public noncomputable section

open Filter Set Metric Polynomial
open scoped Topology

namespace ComplexGeometry

variable {m : ℕ} {F G : ℂ → ℂ}

theorem powerResidue_sub (hm : 0 < m) (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) :
    powerResidue m (F - G) = powerResidue m F - powerResidue m G := by
  apply powerResidue_eq_of_ne hm (hF.sub hG)
    ((analyticAt_powerResidue hm hF).sub (analyticAt_powerResidue hm hG)).continuousAt
  intro t ht
  simp only [Pi.sub_apply, powerResidue_of_ne m _ ht, sub_div, Finset.sum_sub_distrib]

/-- The pairings with all holomorphic test functions agree at the
center exactly when the two representatives agree modulo `z^m`. -/
theorem powerResidue_mul_eq_iff (hm : 0 < m) (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) :
    (∀ H : ℂ → ℂ, AnalyticAt ℂ H 0 → powerResidue m (F * H) 0 = powerResidue m (G * H) 0) ↔
      ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), F z - G z = z ^ m * K z := by
  have he := not_congr (exists_powerResidue_ne_zero_iff hm (hF.sub hG))
  rw [not_lt, natCast_le_analyticOrderAt (hF.sub hG)] at he
  simp only [not_exists, not_and, not_not, Pi.sub_apply, sub_zero, smul_eq_mul] at he
  rw [← he]
  refine forall_congr' fun H ↦ imp_congr_right fun hH ↦ ?_
  rw [sub_mul, powerResidue_sub hm (hF.mul hH) (hG.mul hH), Pi.sub_apply, sub_eq_zero]

/-- A relation among sums on regular fibers holds as an equality of
germs as soon as it holds on a set accumulating at the center. -/
theorem sum_powerResidue_eventuallyEq {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (f : ι → ℂ → ℂ) (hn : ∀ i ∈ s, 0 < n i) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0)
    (hG : AnalyticAt ℂ G 0)
    (he : ∃ᶠ t in 𝓝[≠] (0 : ℂ), (∑ i ∈ s, ∑ z ∈ nthRootsFinset (n i) t,
      f i z / ((n i : ℂ) * z ^ (n i - 1))) = G t) :
    (fun t ↦ ∑ i ∈ s, powerResidue (n i) (f i) t) =ᶠ[𝓝 (0 : ℂ)] G := by
  have ha : AnalyticAt ℂ (fun t ↦ ∑ i ∈ s, powerResidue (n i) (f i) t) 0 :=
    s.analyticAt_fun_sum fun i hi ↦ analyticAt_powerResidue (hn i hi) (hf i hi)
  apply (ha.frequently_eq_iff_eventually_eq hG).mp
  apply (he.and_eventually self_mem_nhdsWithin).mono
  rintro t ⟨ht, ht0⟩
  simpa only [powerResidue_of_ne _ _ (show t ≠ 0 from ht0)] using ht

end ComplexGeometry
