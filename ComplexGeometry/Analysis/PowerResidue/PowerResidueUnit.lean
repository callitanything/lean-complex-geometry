module

import ComplexGeometry.Analysis.PowerResidue.PowerResidueLinear
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
public import ComplexGeometry.Analysis.PowerResidue.Basic

/-!
# A normalized simple principal part for a multiple fiber
-/

@[expose] public noncomputable section

open Filter Set Metric Polynomial
open scoped Topology

namespace ComplexGeometry

variable {m a : ℕ} {F G u : ℂ → ℂ}

theorem powerResidue_pow_pred (hm : 0 < m) :
    powerResidue m (fun z ↦ z ^ (m - 1)) = fun _ ↦ 1 := by
  apply powerResidue_eq_of_ne hm (analyticAt_id.pow _) continuousAt_const
  intro t ht
  have hc : (nthRootsFinset m t).card = m := by
    classical
    have hp := Complex.isPrimitiveRoot_exp m hm.ne'
    rw [nthRootsFinset_def, Multiset.toFinset_card_of_nodup (hp.nthRoots_nodup ht),
      hp.card_nthRoots, ite_eq_left (IsAlgClosed.exists_pow_nat_eq _ hm)]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  calc
    _ = ∑ _z ∈ nthRootsFinset m t, (1 : ℂ) / m := by
      apply Finset.sum_congr rfl
      intro z hz
      have hz0 : z ≠ 0 := fun h ↦ ht (by
        rw [← (mem_nthRootsFinset hm t).mp hz, h, zero_pow hm.ne'])
      field_simp
      rfl
    _ = 1 := by rw [Finset.sum_const, hc, nsmul_eq_mul, mul_one_div, div_self hm0]

/-- In coordinates with `t = z^m`, the multiplier `z^(m-1-a) / u(z)`
makes the residue sum identically one near the origin. -/
theorem powerResidue_normalize (ha : a < m) (hu : u 0 ≠ 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), F z = z ^ a * u z) (hu' : ContinuousAt u 0) :
    powerResidue m (fun z ↦ F z * (z ^ (m - 1 - a) / u z)) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
  have hm : 0 < m := ha.bot_lt
  rw [← powerResidue_pow_pred hm]
  apply powerResidue_congr hm
  filter_upwards [he, hu'.eventually_ne hu] with z hz hzu
  rw [hz]
  have hez : z ^ a * z ^ (m - 1 - a) = z ^ (m - 1) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  field_simp
  exact hez

theorem exists_powerResidue_eq_one (hF : AnalyticAt ℂ F 0)
    (hlt : analyticOrderAt F 0 < m) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      powerResidue m (F * G) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
  have he := Nat.cast_analyticOrderNatAt (ne_top_of_lt hlt)
  have ha : analyticOrderNatAt F 0 < m := by exact_mod_cast he.trans_lt hlt
  obtain ⟨u, hu, hu0, hfu⟩ := hF.analyticOrderAt_eq_natCast.mp he.symm
  refine ⟨fun z ↦ z ^ (m - 1 - analyticOrderNatAt F 0) / u z,
    (analyticAt_id.pow _).div hu hu0, powerResidue_normalize ha hu0 ?_ hu.continuousAt⟩
  simpa only [sub_zero, smul_eq_mul] using hfu

theorem powerResidue_mul_zero_of_le (hm : 0 < m) (hF : AnalyticAt ℂ F 0)
    (hG : AnalyticAt ℂ G 0) (hle : m ≤ analyticOrderAt F 0) :
    powerResidue m (F * G) 0 = 0 := by
  have hh : m ≤ analyticOrderAt (F * G) 0 := by
    rw [analyticOrderAt_mul hF hG]
    exact hle.trans le_self_add
  rw [powerResidue_zero, (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (hF.mul hG)).mp hh (m - 1) (by omega), zero_div]

/-- The radical of the pairing at the central fiber is the ideal `(z^m)`.
The order on the right includes the identically zero germ. -/
theorem exists_powerResidue_ne_zero_iff (hm : 0 < m) (hF : AnalyticAt ℂ F 0) :
    (∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ powerResidue m (F * G) 0 ≠ 0) ↔
      analyticOrderAt F 0 < m := by
  constructor
  · rintro ⟨G, hG, hn⟩
    exact lt_of_not_ge fun hle ↦ hn (powerResidue_mul_zero_of_le hm hF hG hle)
  · intro hlt
    obtain ⟨G, hG, he⟩ := exists_powerResidue_eq_one hF hlt
    exact ⟨G, hG, by rw [he.eq_of_nhds]; exact one_ne_zero⟩

end ComplexGeometry
