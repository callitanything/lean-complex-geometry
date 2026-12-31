module

public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalOrderUnique
import Mathlib.Tactic.Linarith

/-!
# Independence of the ratio from a component presentation

Orders of powers determine the nonnegative rational ratio uniquely.
It suffices to compare at one common denominator.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {b : B} {q q' : ℚ}

theorem HasFiberRatioAt.unique (h : HasFiberRatioAt hp u b q)
    (h' : HasFiberRatioAt hp u b q') (ho : IsOpenMap p) (hc : IsClosedMap p)
    (hs : Surjective p) : q = q' := by
  have hf : ∀ k : ℕ, ⌊(k : ℚ) * q⌋₊ = ⌊(k : ℚ) * q'⌋₊ := by
    intro k
    exact (h.order ho hc hs k).unique (h'.order ho hc hs k) ho
  have hle : ∀ a b : ℚ, 0 ≤ b →
      (∀ k : ℕ, ⌊(k : ℚ) * a⌋₊ = ⌊(k : ℚ) * b⌋₊) → a ≤ b := by
    intro a b hb he
    by_contra hn
    have hd : 0 < a - b := sub_pos.mpr (lt_of_not_ge hn)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (a - b))
    have hk' : 1 < (k : ℚ) * (a - b) := by
      have hh := mul_lt_mul_of_pos_right hk hd
      have hi : (1 / (a - b)) * (a - b) = 1 := by field_simp
      linarith
    have hlo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) hb)
    have hhi := Nat.lt_floor_add_one ((k : ℚ) * a)
    rw [he k] at hhi
    nlinarith
  exact le_antisymm (hle q q' h'.nonneg hf) (hle q' q h.nonneg (fun k ↦ (hf k).symm))

end ComplexGeometry.LineCocycle
