module

public import ComplexGeometryHRR.CocycleCharacter
public import AtiyahSinger.Topology.ChernCharacterKZero
public import AtiyahSinger.Topology.ChernCharacterNormalization

@[expose] public section

/-! Use the actual vector bundle of the cocycle in the topological K-ring. -/
noncomputable section
open Bundle CategoryTheory AtiyahSinger AtiyahSinger.ComplexBundle ComplexGeometry
namespace IndexInterop

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] (K : LineCocycle E X ι)

attribute [local instance] normOnFiber scalarsOnFiber
local instance : TopologicalSpace (TotalSpace Unit K.bundleCore.Fiber) :=
  unitTopology K.bundleCore.Fiber
local instance : IsFiniteRank K.bundleCore.Fiber := line_finite K.bundleCore.Fiber

def cocycleKClass : ComplexKZero X := kZeroClass K.bundleCore.Fiber

theorem cocycleKClass_zero :
    chernCharacterKZeroComponent X 0 (cocycleKClass K) = singularCohomologyOne ℚ X := by
  let h := (nonempty_continuousHermitianMetric K.bundleCore.Fiber).some
  unfold cocycleKClass
  rw [chernCharacterKZeroComponent_bundle K.bundleCore.Fiber h,
    globalChernCharacterComponent_zero_of_finrank _ _ 1 (line_rank K.bundleCore.Fiber),
    Nat.cast_one, one_smul]

theorem cocycleKClass_first :
    chernCharacterKZeroComponent X 1 (cocycleKClass K) =
      singularCohomologyRationalization X 2 (indexChern K) := by
  let h := (nonempty_continuousHermitianMetric K.bundleCore.Fiber).some
  exact (chernCharacterKZeroComponent_bundle K.bundleCore.Fiber h 1).trans
    (cocycle_character_first K h)

end IndexInterop
