module

import ComplexGeometry.Fibration.Evaluation.Floor.RemainderCriterion
import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatioUnique
import Mathlib.Tactic.FieldSimp
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree
import ComplexGeometry.Fibration.Evaluation.Floor.RemainderPresentation
import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedRatio

/-!
# Fiber ratios of the section left after removing full fibers

The ratio is the fractional part of the original ratio times the
exponent. A nowhere vanishing remainder forces the exponent to clear
every local denominator.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CurveDivisor

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u : L.sections}
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  [T1Space B] {q : B → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFiberRatioAt hp u b (q b)) (k : ℕ)

theorem hasFiberRatioAt_floorRemainder (b : B) :
    HasFiberRatioAt hp (floorRemainder ho hc hs h k) b
      ((k : ℚ) * q b - ((floorDivisor ho hc hs h k b).toNat : ℚ)) := by
  rcases h b with ⟨hq, hf⟩ | ⟨U, hb, hU, t, ht, J, hJ, hne, κ, A, s, m, a,
    hT, hu, ha, hm, hq⟩
  · left
    constructor
    · rw [floorDivisor_apply, hq]
      simp
    · intro x hx
      exact floorRemainder_ne_zero_of_ne_zero ho hc hs h k (hf x hx)
  · let _ : Fintype J := hJ
    let _ : Nonempty J := hne
    have hle := floorDivisor_mul_le_of_presentations ho hc hs h k hb hU ht hT hu ha hm
    have hrem := presents_floorRemainder ho hc hs h k hb hU ht hT hu ha hm
    have he (j : J) :
        (remainderWeights m a k (floorDivisor ho hc hs h k b).toNat j : ℚ) / m j =
          (k : ℚ) * ((a j : ℚ) / m j) - ((floorDivisor ho hc hs h k b).toNat : ℚ) := by
      have hmj : (m j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm j).ne'
      have hadd : (remainderWeights m a k (floorDivisor ho hc hs h k b).toNat j : ℚ) +
          ((floorDivisor ho hc hs h k b).toNat : ℚ) * m j = (k : ℚ) * a j := by
        exact_mod_cast remainderWeights_add m a k _ hle j
      field_simp
      nlinarith
    right
    refine ⟨U, hb, hU, t, ht, J, hJ, hne, κ, A, s, m,
      remainderWeights m a k (floorDivisor ho hc hs h k b).toNat,
      hT, hrem, ha, hm, ?_⟩
    apply le_antisymm
    · apply Finset.le_inf'
      intro j hj
      rw [he]
      have hmin : q b ≤ (a j : ℚ) / m j := by
        rw [hq]
        exact Finset.inf'_le _ hj
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg k)) _
    · obtain ⟨j, hj, hjq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j ↦ (a j : ℚ) / m j)
      have hmin := Finset.inf'_le (fun j ↦
        (remainderWeights m a k (floorDivisor ho hc hs h k b).toNat j : ℚ) / m j) hj
      rw [he, ← hjq, ← hq] at hmin
      exact hmin

theorem floorRemainder_nowhere_zero_iff_dvd [CompactSpace B] (hk : 0 < k) :
    (∀ x, (floorRemainder ho hc hs h k).val x ≠ 0) ↔
      commonDenominator (ratioDivisor ho hc hs h) ∣ k ∧
        ∀ b, HasProportionalFiberAt hp u b (q b) := by
  constructor
  · intro hn
    have hclear : ∀ b, ((floorDivisor ho hc hs h k b).toNat : ℚ) = (k : ℚ) * q b := by
      intro b
      have hz : HasFiberRatioAt hp (floorRemainder ho hc hs h k) b 0 :=
        Or.inl ⟨rfl, fun x hx ↦ hn x⟩
      have he := (hasFiberRatioAt_floorRemainder ho hc hs h k b).unique hz ho hc hs
      linarith
    have hd := (floorDivisor_toNat_eq_iff_commonDenominator ho hc hs h k).mp hclear
    refine ⟨hd, ?_⟩
    apply (floorRemainder_nowhere_zero_iff ho hc hs h k hk ?_).mp hn
    intro b
    exact (floorDivisor_toNat_eq_iff ho hc hs h k b).mp (hclear b)
  · rintro ⟨hd, hp'⟩
    apply (floorRemainder_nowhere_zero_iff ho hc hs h k hk ?_).mpr hp'
    intro b
    exact (floorDivisor_toNat_eq_iff ho hc hs h k b).mp
      ((floorDivisor_toNat_eq_iff_commonDenominator ho hc hs h k).mpr hd b)

end ComplexGeometry.LineCocycle
