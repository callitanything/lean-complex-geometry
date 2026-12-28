module

public import ComplexGeometry.Analysis.Gluing.Majorant.RemainderBound
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Polynomial arcs detect finite orders of analytic compositions
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal

namespace ComplexGeometry.SeriesMajorant

variable {V W Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Keep all terms of order strictly below n. -/
def truncate (n : ℕ) (a : ℕ → V) (k : ℕ) := if k < n then a k else 0

omit [NormedSpace ℂ V] in
theorem truncate_eq {n k : ℕ} (a : ℕ → V) (h : k < n) : truncate n a k = a k :=
  ite_eq_left h

omit [NormedSpace ℂ V] in
theorem truncate_zero {n k : ℕ} (a : ℕ → V) (h : n ≤ k) : truncate n a k = 0 :=
  ite_eq_right (not_lt.mpr h)

def jet (n : ℕ) (a : ℕ → V) (t : ℂ) : V := ∑ k ∈ range n, t ^ k • a k

theorem arc_sum (a : ℕ → V) (t : ℂ) :
    (arc a).sum t = ∑' k, t ^ k • a k := by
  simp only [FormalMultilinearSeries.sum,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    arc_coeff]

theorem jet_eq_sum (n : ℕ) (a : ℕ → V) : jet n a = (arc (truncate n a)).sum := by
  funext t
  rw [arc_sum,tsum_eq_sum (s := range n)]
  · exact sum_congr rfl fun k hk ↦ congrArg (t ^ k • ·) (truncate_eq a (mem_range.mp hk)).symm
  · intro k hk
    rw [truncate_zero a (le_of_not_gt (mt mem_range.mpr hk)), smul_zero]

theorem has_jet [CompleteSpace V] (n : ℕ) (a : ℕ → V) :
    HasFPowerSeriesAt (jet n a) (arc (truncate n a)) 0 := by
  rw [jet_eq_sum]
  apply HasFPowerSeriesOnBall.hasFPowerSeriesAt
    ((arc (truncate n a)).hasFPowerSeriesOnBall _)
  have h : (arc (truncate n a)).radius = ⊤ := by
    apply FormalMultilinearSeries.radius_eq_top_of_forall_image_add_eq_zero _ n
    intro m
    rw [← norm_eq_zero, arc_norm, truncate_zero a (by omega),norm_zero]
  simp [h]

theorem jet_zero [CompleteSpace V] {a : ℕ → V} (h : a 0 = 0) (n : ℕ) :
    jet n a 0 = 0 := by
  rw [← (has_jet n a).coeff_zero 1]
  change (arc (truncate n a)).coeff 0 = 0
  simp [truncate,h]

theorem coeff_at_zero [CompleteSpace V] {f : ℂ → V} {p : FormalMultilinearSeries ℂ ℂ V}
    (h : HasFPowerSeriesAt f p 0) (n : ℕ) :
    p.coeff n = (n.factorial : ℂ)⁻¹ • iteratedDeriv n f 0 := by
  obtain ⟨r,hr⟩ := h
  have h₁ : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hr.factorial_smul, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ h₁]
  rfl

end ComplexGeometry.SeriesMajorant
