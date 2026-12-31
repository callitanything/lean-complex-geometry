module

public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree

/-!
# Testing whether a multiple clears all fiber ratios
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  [T1Space B] {q : B → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFiberRatioAt hp u b (q b)) (k : ℕ)

open CurveDivisor

omit [T1Space B] in
theorem floorDivisor_toNat_eq_iff (b : B) :
    ((floorDivisor ho hc hs h k b).toNat : ℚ) = (k : ℚ) * q b ↔ (q b).den ∣ k := by
  rw [floorDivisor_apply, Int.toNat_natCast]
  have he : (⌊(k : ℚ) * q b⌋₊ : ℚ) = (⌊(k : ℚ) * q b⌋ : ℚ) := by
    exact_mod_cast Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg k) (h b).nonneg)
  rw [he]
  exact floor_mul_eq_iff_den_dvd k (q b)

variable [CompactSpace B]

omit [T1Space B] in
theorem floorDivisor_toNat_eq_iff_commonDenominator :
    (∀ b, ((floorDivisor ho hc hs h k b).toNat : ℚ) = (k : ℚ) * q b) ↔ commonDenominator (ratioDivisor ho hc hs h) ∣ k := by
  rw [commonDenominator_dvd_iff]
  simp only [ratioDivisor_apply]
  exact forall_congr' (fun b ↦ floorDivisor_toNat_eq_iff ho hc hs h k b)

omit [T1Space B] in
theorem floorDivisor_commonDenominator (b : B) :
    ((floorDivisor ho hc hs h (commonDenominator (ratioDivisor ho hc hs h)) b).toNat : ℚ) =
      (commonDenominator (ratioDivisor ho hc hs h) : ℚ) * q b := by
  exact (floorDivisor_toNat_eq_iff_commonDenominator ho hc hs h _).mpr dvd_rfl b

end ComplexGeometry.LineCocycle
