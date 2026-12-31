module
public import ComplexGeometry.Divisor.Weight.WeightedTensor
public import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.LineBundle.Presentation

/-! # Picard classes of finite weighted tensor products -/

public noncomputable section
open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle

variable {E X J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [Fintype J] {ι : J → Type*}
  (L : ∀ j, LineCocycle E X (ι j)) (m : J → ℕ)

/-- The Picard class of a weighted tensor is the product of its factors. -/
theorem picardClass_weightedTensor :
    (weightedTensor L m).picardClass = ∏ j, (L j).picardClass ^ m j := by
  classical
  let T (s : Finset J) := weightedTensor L (fun j ↦ if j ∈ s then m j else 0)
  have hT (s : Finset J) (x y : X) :
      (T s).factor ((T s).indexAt y) ((T s).indexAt x) y =
        ∏ j ∈ s, (L j).factor ((L j).indexAt y) ((L j).indexAt x) y ^ m j := by
    change (∏ j, (L j).factor ((L j).indexAt y) ((L j).indexAt x) y ^
      (if j ∈ s then m j else 0)) = _
    rw [← Finset.prod_subset (Finset.subset_univ s) (by
      intro j _ hj
      rw [ite_eq_right hj,pow_zero])]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_left hj]
  suffices ∀ s : Finset J, (T s).picardClass = ∏ j ∈ s, (L j).picardClass ^ m j by
    simpa [T] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    let e : (T ∅).Iso ((trivial E X).power 0) := isoOfFactorEq _ _ (by
      intro x
      filter_upwards [] with y
      rw [hT,Finset.prod_empty]
      exact (zpow_zero _).symm)
    rw [e.picardClass_eq, picardClass_power, zpow_zero, Finset.prod_empty]
  | @insert j s hj ih =>
    let e : (T (insert j s)).Iso (((L j).power (m j : ℤ)).tensor (T s)) :=
      isoOfFactorEq _ _ (by
        intro x
        filter_upwards [] with y
        rw [hT,Finset.prod_insert hj]
        change _ = (L j).factor ((L j).indexAt y) ((L j).indexAt x) y ^ (m j : ℤ) *
          (T s).factor ((T s).indexAt y) ((T s).indexAt x) y
        rw [hT,zpow_natCast])
    rw [e.picardClass_eq,picardClass_tensor,picardClass_power,zpow_natCast,ih,Finset.prod_insert hj]
end ComplexGeometry.LineCocycle
