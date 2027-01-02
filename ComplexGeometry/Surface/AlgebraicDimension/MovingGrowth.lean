module

import ComplexGeometry.LineBundle.Growth.EffectiveComparison
import ComplexGeometry.Surface.AlgebraicDimension.BigDivisor
public import Mathlib.Analysis.SpecificLimits.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# Uniform quadratic growth in every residue class for a fixed twist
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {κ : Type*} {K : LineCocycle E M κ} {s : L.sections} {t : K.sections}
variable [ConnectedSpace M]
variable (d : finrank ℂ E = 2) {ν : Type*} (B : LineCocycle E M ν)
  {m : ℕ} {u : (K.power m).sections}

/-- If a positive effective divisor occurs inside one positive power of a line,
the estimate holds even in degrees not divisible by that power. -/
theorem eventually_quadratic_twist_of_divides_power (hm : 0 < m)
    (hs : Dense {x | s.val x ≠ 0}) (hp : 0 < L.intersectionNumber d L)
    (hu : Dense {x | u.val x ≠ 0}) (hd : DividesSection s u) :
    ∀ᶠ n : ℕ in atTop, ((n / m : ℕ) : ℤ) ^ 2 ≤
      4 * (finrank ℂ (B.tensor (K.power n)).sections : ℤ) := by
  have hv (i : Fin m) : ∀ᶠ k : ℕ in atTop, (k : ℤ) ^ 2 ≤
      4 * (finrank ℂ (B.tensor (K.power (i.val + m * k : ℕ))).sections : ℤ) := by
    let R := B.tensor (K.power i.val)
    filter_upwards [eventually_quadratic_twist d R hs hp] with k hk
    have h := hd.finrank_tensor_power_le hs hu R k
    unfold R at h
    rw [power_power, (B.tensorAssoc (K.power i.val) (K.power _)).finrank_eq,
      ((Iso.refl B).tensor (K.powerAddIso _ _)).finrank_eq] at h
    rw [Nat.cast_add, Nat.cast_mul]
    exact hk.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by decide))
  filter_upwards [(Nat.tendsto_div_const_atTop hm.ne').eventually
    (Filter.eventually_all.mpr hv)] with n hn
  have h := hn ⟨n % m, Nat.mod_lt n hm⟩
  change ((n / m : ℕ) : ℤ) ^ 2 ≤
    4 * (finrank ℂ (B.tensor (K.power ((n % m + m * (n / m) : ℕ) : ℤ))).sections : ℤ) at h
  rwa [Nat.mod_add_div] at h

theorem eventually_nonzero_twist_of_divides_power (hm : 0 < m)
    (hs : Dense {x | s.val x ≠ 0}) (hp : 0 < L.intersectionNumber d L)
    (hu : Dense {x | u.val x ≠ 0}) (hd : DividesSection s u) :
    ∀ᶠ n : ℕ in atTop, ∃ v : (B.tensor (K.power n)).sections, v ≠ 0 := by
  filter_upwards [eventually_quadratic_twist_of_divides_power d B hm hs hp hu hd,
    eventually_ge_atTop m] with n hn hnm
  have hp' : 0 < n / m := Nat.div_pos hnm hm
  have hpos : 0 < ((n / m : ℕ) : ℤ) ^ 2 := by positivity
  have := nontrivial_of_finrank_pos
    (show 0 < finrank ℂ (B.tensor (K.power n)).sections by omega)
  exact exists_ne 0

end ComplexGeometry.LineCocycle
