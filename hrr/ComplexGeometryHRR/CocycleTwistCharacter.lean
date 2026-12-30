module

public import ComplexGeometryHRR.CocycleKClass
public import ComplexGeometryHRR.ToddSeries

@[expose] public section

/-! The degree-two character of a twist by the original cocycle. -/
noncomputable section
open Bundle CategoryTheory AtiyahSinger AtiyahSinger.ComplexBundle ComplexGeometry
namespace IndexInterop

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

theorem character_twist_first (u v : ComplexKZero X) (r : ℚ)
    (hu : chernCharacterKZeroComponent X 0 u = r • singularCohomologyOne ℚ X)
    (hv : chernCharacterKZeroComponent X 0 v = singularCohomologyOne ℚ X) :
    chernCharacterKZeroComponent X 1 (u * v) =
      r • chernCharacterKZeroComponent X 1 v + chernCharacterKZeroComponent X 1 u := by
  apply singularEvenCohomologyOf_injective ℚ X 1
  rw [chernCharacterKZeroComponent_mul]
  refine (coeff_series_mul (fun i ↦ chernCharacterKZeroComponent X i u)
    (fun i ↦ chernCharacterKZeroComponent X i v) 1).symm.trans ?_
  rw [PowerSeries.coeff_one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [series, PowerSeries.coeff_mk, hu, hv, map_add, map_smul,
    singularEvenCohomologyOf_one, mul_one, mul_smul_comm]
  rw [add_comm]

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] (K : LineCocycle E X ι)

theorem cocycle_twist_character (F : X → Type) [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (h : ContinuousHermitianMetric F) (r : ℕ) (hr : ∀ x, Module.finrank ℂ (F x) = r) :
    let k : singularCohomology ℚ X 2 := singularCohomologyRationalization X 2 (indexChern K)
    chernCharacterKZeroComponent X 1 (kZeroClass F * cocycleKClass K) =
      (r : ℚ) • k + globalChernCharacterComponent F h 1 := by
  intro k
  have hc := (chernCharacterKZeroComponent_bundle F h 0).trans
    (globalChernCharacterComponent_zero_of_finrank F h r hr)
  refine (character_twist_first _ _ _ hc (cocycleKClass_zero K)).trans ?_
  exact congrArg₂ (· + ·) (congrArg ((r : ℚ) • ·) (show chernCharacterKZeroComponent X 1
    (cocycleKClass K) = k from cocycleKClass_first K)) (chernCharacterKZeroComponent_bundle F h 1)

end IndexInterop
