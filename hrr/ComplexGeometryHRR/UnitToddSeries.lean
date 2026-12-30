module

public import ComplexGeometryHRR.TrivialCoefficientClass
public import ComplexGeometryHRR.SurfaceTodd

@[expose] public section

/-! The Chern character of the coefficient unit is the multiplicative unit. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  (F : X → Type) [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F] (g : ContinuousHermitianMetric F)

theorem unit_character_cup_todd :
    cupSeries (fun j ↦ chernCharacterKZeroComponent X j (1 : ComplexKZero X))
      (toddClassComponent F g) = toddClassComponent F g := by
  apply series_ext
  rw [series_cup, character_one_series, one_mul]

end IndexInterop
