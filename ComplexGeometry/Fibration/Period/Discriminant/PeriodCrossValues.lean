module

public import ComplexGeometry.Curve.Degree.SimpleZerosDegree
public import ComplexGeometry.Fibration.Period.Discriminant.Polynomial

/-!
# The relation between the weight four and weight six coefficients in degree zero
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {κ : Type*} {R : LineCocycle ℂ B κ}

theorem cross_coeff_of_degree_zero (hd : R.degree = 0) (s t : R.sections) (i j : κ)
    (b c : B) : R.coeff s.val i b * R.coeff t.val j c = R.coeff s.val j c * R.coeff t.val i b := by
  have h := cross_values_of_degree_zero hd s t b c
  simp only [coeff]
  linear_combination (R.factor (R.indexAt b) i b * R.factor (R.indexAt c) j c) * h

theorem cross_period_coeff_of_degree_zero (hd : R.degree = 0)
    (s : (R.power (-4)).sections) (t : (R.power (-6)).sections)
    (i j : κ) (b c : B) :
    (R.power (-4)).coeff s.val i b ^ 3 * (R.power (-6)).coeff t.val j c ^ 2 =
      (R.power (-4)).coeff s.val j c ^ 3 * (R.power (-6)).coeff t.val i b ^ 2 := by
  have hs : s.val ^ 3 ∈ (R.power (-12)).sections := by
    have hh := (R.power (-4)).pow_mem_power s.property 3
    rw [R.power_power] at hh
    exact hh
  have ht : t.val ^ 2 ∈ (R.power (-12)).sections := by
    have hh := (R.power (-6)).pow_mem_power t.property 2
    rw [R.power_power] at hh
    exact hh
  have h := cross_coeff_of_degree_zero (R := R.power (-12))
    (by rw [degree_power,hd,mul_zero]) ⟨_,hs⟩ ⟨_,ht⟩ i j b c
  simp only [coeff,power,Pi.pow_apply,zpow_neg,zpow_ofNat,mul_pow,inv_pow,← pow_mul] at h ⊢
  exact h

end ComplexGeometry.LineCocycle
