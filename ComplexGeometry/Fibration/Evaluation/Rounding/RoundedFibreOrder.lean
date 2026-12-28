module

public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDivisor
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor

/-!
# Rounding a divisor specified by fibre ratios

Each coefficient is nonnegative. The resulting integral divisor
records the full fibres in the given power of the section.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CurveDivisor

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u : L.sections}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {Q : Function.locallyFinsupp B ℚ} (h : ∀ b, HasFibreRatioAt hp u b (Q b)) (k : ℕ)

include h

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem roundedDivisor_nonneg_of_fibreRatio :
    0 ≤ roundedDivisor Q k := by
  intro b
  rw [roundedDivisor_apply]
  exact Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (h b).nonneg)

theorem hasVerticalOrderAt_roundedDivisor (ho : IsOpenMap p) (hc : IsClosedMap p)
    (hs : Surjective p) (b : B) :
    HasVerticalOrderAt hp (L.powSection u k) b (roundedDivisor Q k b).toNat := by
  have hnonneg : 0 ≤ (k : ℚ) * Q b := mul_nonneg (Nat.cast_nonneg _) (h b).nonneg
  have hfloor : (roundedDivisor Q k b).toNat = ⌊(k : ℚ) * Q b⌋₊ := by
    apply Int.ofNat_injective
    change (((roundedDivisor Q k b).toNat : ℕ) : ℤ) = (⌊(k : ℚ) * Q b⌋₊ : ℤ)
    rw [Int.toNat_of_nonneg ((roundedDivisor_nonneg_of_fibreRatio h k) b),
      roundedDivisor_apply, Int.natCast_floor_eq_floor hnonneg]
  rw [hfloor]
  exact (h b).order ho hc hs k

end ComplexGeometry.LineCocycle
