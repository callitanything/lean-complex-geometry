module

import ComplexGeometry.Surface.AlgebraicDimension.MovingGrowth
import ComplexGeometry.LineBundle.Growth.Powers
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Growth of powers of an effective line of positive square
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {A : LineCocycle E M μ}
  {d : finrank ℂ E = 2}

private theorem div_upper (m n : ℕ) (hm : 0 < m) (hn : m ≤ n) :
    n + 1 ≤ 2 * m * (n / m) := by
  have h := Nat.mod_add_div n m
  have h₁ := Nat.mod_lt n hm
  have h₂ : m ≤ m * (n / m) := Nat.le_mul_of_pos_right m (Nat.div_pos hn hm)
  rw [mul_assoc]
  omega

theorem quadratic_power_of_effective (hl : 0 < L.intersectionNumber d L)
    {m : ℕ} (hm : 0 < m) {s : (L.power m).sections} (hs : s ≠ 0) :
    ∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n + 1) ^ 2 ≤ B * finrank ℂ (L.power n).sections ∧
        finrank ℂ (L.power n).sections ≤ C * (n + 1) ^ 2 := by
  have hp : 0 < (L.power m).intersectionNumber d (L.power m) := by
    rw [intersectionNumber_power_left, intersectionNumber_power_right]
    positivity
  have hd := dense_nonzero hs
  have h := eventually_quadratic_twist_of_divides_power d (trivial E M) hm hd hp hd
    (DividesSection.refl s)
  obtain ⟨C,hC,he⟩ := L.exists_finrank_power_bound
  rw [d] at he
  refine ⟨(2*m)^2 * 4, C, by positivity, hC, ?_⟩
  filter_upwards [h,eventually_ge_atTop m] with n hn hnm
  rw [(L.power n).trivialTensor.finrank_eq] at hn
  refine ⟨(Nat.pow_le_pow_left (div_upper m n hm hnm) 2).trans ?_, he n⟩
  rw [mul_pow, mul_assoc]
  apply Nat.mul_le_mul_left
  exact_mod_cast hn

end ComplexGeometry.LineCocycle
