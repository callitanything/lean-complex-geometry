module

public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Divisor.Weight.WeightedTensor
public import ComplexGeometry.LineBundle.Presentation

/-!
# Intersection with finite weighted tensor products
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (d : finrank ℂ E = 2)
  {J : Type*} [Fintype J] {ι : J → Type*} (L : ∀ j, LineCocycle E X (ι j))
  (m : J → ℕ) {κ : Type*} (K : LineCocycle E X κ)

theorem intersectionNumber_weightedTensor_left :
    (weightedTensor L m).intersectionNumber d K =
      ∑ j, (m j : ℤ) * (L j).intersectionNumber d K := by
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
  suffices ∀ s : Finset J, (T s).intersectionNumber d K =
      ∑ j ∈ s, (m j : ℤ) * (L j).intersectionNumber d K by
    simpa [T] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    let e : (T ∅).Iso (K.power 0) := isoOfFactorEq _ _ (by
      intro x
      filter_upwards [] with y
      rw [hT,Finset.prod_empty]
      exact (zpow_zero _).symm)
    rw [e.intersectionNumber_left, intersectionNumber_power_left, zero_mul, Finset.sum_empty]
  | @insert j s hj ih =>
    let e : (T (insert j s)).Iso (((L j).power (m j : ℤ)).tensor (T s)) :=
      isoOfFactorEq _ _ (by
        intro x
        filter_upwards [] with y
        rw [hT,Finset.prod_insert hj]
        change _ = (L j).factor ((L j).indexAt y) ((L j).indexAt x) y ^ (m j : ℤ) *
          (T s).factor ((T s).indexAt y) ((T s).indexAt x) y
        rw [hT,zpow_natCast])
    rw [e.intersectionNumber_left,intersectionNumber_tensor_left,intersectionNumber_power_left,
      ih,Finset.sum_insert hj]

theorem intersectionNumber_weightedTensor_right :
    K.intersectionNumber d (weightedTensor L m) =
      ∑ j, (m j : ℤ) * K.intersectionNumber d (L j) := by
  rw [intersectionNumber_comm,intersectionNumber_weightedTensor_left]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg ((m j : ℤ) * ·) (intersectionNumber_comm d _ _)

end ComplexGeometry.LineCocycle
