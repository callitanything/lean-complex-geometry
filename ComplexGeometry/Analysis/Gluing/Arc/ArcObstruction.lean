module

public import ComplexGeometry.Analysis.Gluing.Arc.ArcSubstitution
import ComplexGeometry.Analysis.Gluing.Arc.ArcCompatibility
import ComplexGeometry.Analysis.Gluing.Majorant.RemainderBound

/-!
# The obstruction at the next order is a linear cocycle

Compute the coefficient of a composite in two ways. Truncation of the
innermost arc removes its still unknown coefficient in the current degree.
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal

namespace ComplexGeometry.SeriesMajorant

variable {V W Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem remainder_comp [CompleteSpace V]
    {g : V → W} {h : W → Y} {f : V → Y}
    {q : FormalMultilinearSeries ℂ V W} {p : FormalMultilinearSeries ℂ W Y}
    {r : FormalMultilinearSeries ℂ V Y} {a : ℕ → V} {b : ℕ → W} {n : ℕ}
    (hg : HasFPowerSeriesAt g q 0) (hf : HasFPowerSeriesAt f r 0) (he : g 0 = 0)
    (hh : HasFPowerSeriesAt h p 0) (heq : h ∘ g =ᶠ[𝓝 0] f)
    (hn : 0 < n) (ha : a 0 = 0) (hb : ∀ k, 0 < k → k < n → b k = substArc q a k) :
    remainder p b n + fderiv ℂ h 0 (remainder q a n) = remainder r a n := by
  let t := truncate n a
  have ht : t 0 = 0 := (truncate_eq a hn).trans ha
  have hl : ∀ k, 0 < k → k < n → t k = a k := fun k _ hk ↦ truncate_eq a hk
  have hj : ∀ k, 0 < k → k < n → substArc q t k = b k := by
    intro k hk hk'
    rw [hb k hk hk']
    exact substArc_congr q fun l hp hle ↦ hl l hp (lt_of_le_of_lt hle hk')
  have hi := substArc_of_germ hg hf he hh heq ht n
  rw [substArc_split _ hh hn, remainder_congr p hj, substArc_split _ hg hn,
    substArc_split _ hf hn, remainder_congr q hl, remainder_congr r hl,
    show t n = 0 from truncate_zero a le_rfl, map_zero, map_zero, zero_add, zero_add,
    add_comm] at hi
  exact hi

end ComplexGeometry.SeriesMajorant
