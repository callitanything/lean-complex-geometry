module

import ComplexGeometry.Fibration.Period.Discriminant.PeriodCrossValues
import ComplexGeometry.Manifold.Flow.Period.LocalPeriodWeights
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Fibration.Period.Discriminant.Polynomial

/-!
# A common local change of scale for sections in weights four and six
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {κ : Type*} {R : LineCocycle ℂ B κ}

variable (s : (R.power (-4)).sections) (t : (R.power (-6)).sections)
  (hΔ : ∀ b, (R.periodDiscriminantSection s t).val b ≠ 0)

include hΔ

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] in
theorem period_coeff_ne_zero {i : κ} {b : B} (hi : b ∈ R.domain i) :
    (R.power (-4)).coeff s.val i b ≠ 0 ∨ (R.power (-6)).coeff t.val i b ≠ 0 := by
  by_contra! hn
  have hz := ((R.power (-12)).coeff_eq_zero_iff (R.periodDiscriminantSection s t).val
    (i := i) hi).not.mpr (hΔ b)
  rw [R.coeff_periodDiscriminantSection,hn.1,hn.2] at hz
  simp [periodDiscriminant] at hz

/-- Compare with a fixed frame at a fixed reference point. The scale
is holomorphic near the other point, which can be a critical value. -/
theorem exists_period_coeff_scale (hd : R.degree = 0)
    {i j : κ} {b c : B} (hi : b ∈ R.domain i) (hj : c ∈ R.domain j) :
    ∃ a : B → ℂ, ∀ᶠ z in 𝓝 c, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ a z ∧ a z ≠ 0 ∧
      a z ^ 4 * (R.power (-4)).coeff s.val j z = (R.power (-4)).coeff s.val i b ∧
      a z ^ 6 * (R.power (-6)).coeff t.val j z = (R.power (-6)).coeff t.val i b := by
  apply exists_local_period_scale (u := (R.power (-4)).coeff s.val j)
    (v := (R.power (-6)).coeff t.val j) (period_coeff_ne_zero s t hΔ hi)
  filter_upwards [(R.domain j).isOpen.mem_nhds hj] with z hz
  have ho := (R.domain j).isOpen.mem_nhds hz
  exact ⟨(s.property j z hz).contMDiffAt ho,(t.property j z hz).contMDiffAt ho,
    period_coeff_ne_zero s t hΔ hz,cross_period_coeff_of_degree_zero hd s t i j b z⟩

end ComplexGeometry.LineCocycle
