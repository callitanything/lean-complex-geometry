module

public import ComplexGeometry.Analysis.Gluing.Arc.NormalArc
public import ComplexGeometry.Analysis.Removable.RemovableBound
import ComplexGeometry.Analysis.Gluing.Arc.ConvergentArc
import ComplexGeometry.Analysis.Gluing.Arc.TaylorArc

/-!
# Normal coefficients in the reciprocal coordinate

At infinity the power of the reciprocal parameter cancels the growth of
the coefficient. The bound continues across the missing point.
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

open SeriesMajorant

namespace LinearPatches

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {A : Cover ι} {J : LinearPatches A V}

namespace Changes

variable (G : Changes J) {b : ℕ → ℝ} {a : ℕ → ι → ℂ → V} {n : ℕ}

namespace Solution

variable {G} {P : J.NegativeNormal} (S : G.Solution P) {i j : ι} {z t : ℂ}

def invCoeff (i : ι) (w : ℂ) (n : ℕ) : V :=
  fill (fun u ↦ u^n • S.coeff i u⁻¹ n) w

theorem invCoeff_ne (i : ι) {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    S.invCoeff i w n = w^n • S.coeff i w⁻¹ n :=
  fill_of_ne hw _

theorem invCoeff_zero (i : ι) (w : ℂ) : S.invCoeff i w 0 = 0 := by
  simp only [invCoeff,S.zero,smul_zero]
  by_cases hw : w = 0
  · subst w
    simp only [fill,update_self]
    exact tendsto_const_nhds.limUnder_eq
  · exact fill_of_ne hw _

variable [CompleteSpace V] {U : Set ℂ} {w : ℂ}

theorem invCoeff_bound (ho : IsOpen U) (hU : ∀ w ∈ U, w ≠ 0 → w⁻¹ ∈ A.U i)
    (hw : w ∈ U) (n : ℕ) :
    AnalyticAt ℂ (fun u ↦ S.invCoeff i u n) w ∧
      ‖S.invCoeff i w n‖ ≤ (S.scale * weight w) ^ n := by
  refine fill_bound (f := fun u ↦ u^n • S.coeff i u⁻¹ n)
    (b := fun u ↦ (S.scale * weight u) ^ n) ho ?_ ?_ ?_ hw
  · exact (continuous_const.mul (continuous_const.max continuous_norm)).pow _
  · intro u hu he
    have h : AnalyticAt ℂ (fun v : ℂ ↦ v⁻¹) u := analyticAt_id.inv he
    exact (analyticAt_id.pow n).smul ((S.analytic (hU u hu he) n).comp h)
  · intro u hu he
    rw [norm_smul,norm_pow]
    refine (mul_le_mul_of_nonneg_left (S.bound (hU u hu he) n) (by positivity)).trans ?_
    rw [← mul_pow,mul_left_comm,weight_inv he]

/-- Correction in the coordinates with first base variable w = 1/z. -/
def inverseValue (i : ι) (w t : ℂ) : V := (arc (S.invCoeff i w)).sum t

omit [CompleteSpace V] in
theorem inverseValue_ne (i : ι) {w : ℂ} (hw : w ≠ 0) (t : ℂ) :
    S.inverseValue i w t = S.value i w⁻¹ (t*w) := by
  rw [inverseValue,value,arc_sum,arc_sum]
  apply tsum_congr
  intro n
  rw [S.invCoeff_ne i hw,mul_pow,mul_smul]

omit [CompleteSpace V] in
@[simp] theorem inverseValue_zero (i : ι) (w : ℂ) : S.inverseValue i w 0 = 0 := by
  rw [inverseValue,arc_zero,S.invCoeff_zero]

end Solution

end Changes

end LinearPatches

end ComplexGeometry.ProjectiveGrowth
