module

public import ComplexGeometry.Fibration.Evaluation.Ratio.FibreRatio
public import ComplexGeometry.Fibration.VerticalDivisor.WholeFibreOrder

/-!
# The effective divisor of rounded multiplicities on the base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {q : B → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFibreRatioAt hp u b (q b)) (k : ℕ)

def floorDivisor : Function.locallyFinsupp B ℤ :=
  verticalDivisor hs (fun b ↦ (h b).order ho hc hs k)

theorem floorDivisor_apply (b : B) :
    floorDivisor ho hc hs h k b = (⌊(k : ℚ) * q b⌋₊ : ℤ) := by
  rfl

theorem floorDivisor_nonneg : 0 ≤ floorDivisor ho hc hs h k := by
  exact verticalDivisor_nonneg hs _

theorem hasVerticalOrderAt_floorDivisor (b : B) :
    HasVerticalOrderAt hp (L.powSection u k) b (floorDivisor ho hc hs h k b).toNat := by
  rw [floorDivisor_apply, Int.toNat_natCast]
  exact (h b).order ho hc hs k

theorem floorDivisor_add_le (l : ℕ) :
    floorDivisor ho hc hs h k + floorDivisor ho hc hs h l ≤ floorDivisor ho hc hs h (k + l) := by
  intro b
  change floorDivisor ho hc hs h k b + floorDivisor ho hc hs h l b ≤
    floorDivisor ho hc hs h (k + l) b
  simp only [floorDivisor_apply, ← Int.natCast_add]
  norm_cast
  apply Nat.le_floor
  have hq := (h b).nonneg
  have hk : (0 : ℚ) ≤ (k : ℚ) * q b := mul_nonneg (Nat.cast_nonneg _) hq
  have hl : (0 : ℚ) ≤ (l : ℚ) * q b := mul_nonneg (Nat.cast_nonneg _) hq
  have hsum := add_le_add (Nat.floor_le hk) (Nat.floor_le hl)
  push_cast
  simpa [add_mul] using hsum

end ComplexGeometry.LineCocycle
