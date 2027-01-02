module

public import ComplexGeometry.Analysis.Lattice.Sum.SquareLatticeSum
public import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# An injective grid index for a separated period group
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry



/-- Record the square containing a complex number after dilation. -/
def squarePeriodIndex (r : ℝ) (z : ℂ) : ℤ × ℤ := (⌊r * z.re⌋,⌊r * z.im⌋)

@[simp] theorem squarePeriodIndex_zero (r : ℝ) : squarePeriodIndex r 0 = 0 := by
  simp [squarePeriodIndex]

private theorem dist_lt_of_floor_eq {a b : ℝ} (h : ⌊a⌋ = ⌊b⌋) : |a - b| < 1 := by
  have h₁ := Int.floor_le a
  have h₂ := Int.lt_floor_add_one a
  rw [h] at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le b,Int.lt_floor_add_one b]

theorem norm_lt_of_squarePeriodIndex_eq {r : ℝ} (hr : 0 ≤ r) {z w : ℂ}
    (he : squarePeriodIndex r z = squarePeriodIndex r w) : r * ‖z - w‖ < 2 := by
  have h₁ := dist_lt_of_floor_eq (a := r * z.re) (b := r * w.re) (congrArg Prod.fst he)
  have h₂ := dist_lt_of_floor_eq (a := r * z.im) (b := r * w.im) (congrArg Prod.snd he)
  refine (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) hr).trans_lt ?_
  rw [Complex.sub_re,Complex.sub_im,mul_add,← abs_of_nonneg hr,← abs_mul,← abs_mul,
    mul_sub,mul_sub]
  linarith

private theorem abs_floor_le_add_one (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x,le_abs_self x,neg_le_abs x]

theorem norm_squarePeriodIndex_le {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ‖squarePeriod (squarePeriodIndex r z)‖ ≤ 2 * (r * ‖z‖) + 2 := by
  refine (norm_squarePeriod_le _).trans ?_
  have h₁ := abs_floor_le_add_one (r * z.re)
  have h₂ := abs_floor_le_add_one (r * z.im)
  rw [abs_mul,abs_of_nonneg hr] at h₁ h₂
  simp only [squarePeriodIndex]
  linarith [mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) hr,
    mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) hr]

theorem injective_squarePeriodIndex {δ : ℝ} (hδ : 0 < δ) {L : Submodule ℤ ℂ}
    (hs : ∀ t ∈ L, t ≠ 0 → δ ≤ ‖t‖) :
    Injective (fun z : L ↦ squarePeriodIndex (2 / δ) z.val) := by
  intro z w h
  by_contra hne
  have hd := hs _ (sub_mem z.property w.property) (sub_ne_zero.mpr
    (mt Subtype.ext hne))
  have ht := norm_lt_of_squarePeriodIndex_eq (z := z.val) (w := w.val) (by positivity) h
  have hle := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 / δ by positivity)
  rw [div_mul_cancel₀ _ hδ.ne'] at hle
  exact ht.not_ge hle

end ComplexGeometry
