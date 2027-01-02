module

import ComplexGeometry.LineBundle.Section.Power.MultiplierDegree
import ComplexGeometry.Topology.GroupAction.Proper.FiniteDisplacement
public import ComplexGeometry.Topology.PuncturedSpace.WeightedHeight
public import ComplexGeometry.LineBundle.Section.Power.PairMultiplierCover

/-! # Proper discontinuity of the diagonal multiplier action -/

public section

open Function Set Topology

namespace ComplexGeometry

/-- The multiplier group acts on the punctured plane by diagonal multiplication. -/
instance commonPowerMultipliers_action (a b : ℂˣ) (m : ℕ) :
    MulAction (commonPowerMultipliers a b m) PuncturedComplexPair where
  smul g v := scaleComplexPair g.val v
  one_smul v := by
    change scaleComplexPair (1 : commonPowerMultipliers a b m).val v = v
    apply Subtype.ext
    simp [scaleComplexPair]
  mul_smul g h v := by
    change scaleComplexPair (g * h).val v = scaleComplexPair g.val (scaleComplexPair h.val v)
    apply Subtype.ext
    simp [scaleComplexPair, mul_assoc]

/-- Multipliers whose norms change in the same direction act properly discontinuously. -/
theorem commonPowerMultipliers_properlyDiscontinuous (a b : ℂˣ) {m : ℕ} (hm : 0 < m)
    (hside : (‖(a : ℂ)‖ < 1 ∧ ‖(b : ℂ)‖ < 1) ∨
      (1 < ‖(a : ℂ)‖ ∧ 1 < ‖(b : ℂ)‖)) :
    ProperlyDiscontinuousSMul (commonPowerMultipliers a b m) PuncturedComplexPair := by
  have ha : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero a)
  have hb : 0 < ‖(b : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero b)
  have ha1 : ‖(a : ℂ)‖ ≠ 1 := by rcases hside with h | h <;> linarith [h.1]
  obtain ⟨r,hr,hbr⟩ := exists_positive_common_weight ha hb hside
  apply properlyDiscontinuousSMul_of_finite_integer_displacement
    (commonMultiplierDegree a b m) (finite_commonMultiplierDegree_fiber a b hm)
    (fun p ↦ weightedPairHeight r ‖(a : ℂ)‖ p.2 - weightedPairHeight r ‖(a : ℂ)‖ p.1)
  · exact ((weightedPairHeight_continuous hr _).comp continuous_snd).sub
      ((weightedPairHeight_continuous hr _).comp continuous_fst)
  · intro g x
    have he := weightedPairHeight_scale g.val x ha hb ha1 hbr
      (commonMultiplierDegree a b m g) (commonMultiplierDegree_norm a b hm g)
      (commonMultiplierDegree_norm_snd a b hm g)
    change weightedPairHeight r ‖(a : ℂ)‖ (scaleComplexPair g.val x) -
      weightedPairHeight r ‖(a : ℂ)‖ x = _
    rw [he]
    ring

end ComplexGeometry
