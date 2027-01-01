module

public import ComplexGeometryHRR.LineSignValue
public import ComplexGeometryHRR.CocycleChern

public section

open CategoryTheory AtiyahSinger ComplexGeometry ComplexGeometry.Singular
namespace IndexInterop

variable {E ι : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (L : LineCocycle E X ι)

/-- The integral first Chern class is the negative of the Euler class in the line bundle
orientation convention. The base is in `Type` as required by `LineCocycle.eulerClass`. -/
theorem index_chern_euler : indexChern L = -L.eulerClass := by
  rw [cocycle_euler, line_sign_value, neg_one_zsmul]

/-- The integral Chern class comparison for a line cocycle over a connected, locally compact,
second-countable Hausdorff space. The base is in `Type` to match `LineCocycle.firstChernLift`. -/
theorem index_chern_lift [T2Space X] [ConnectedSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] :
    indexChern L = L.firstChernLift := by
  rw [cocycle_chern, line_sign_value, neg_neg, one_smul]

end IndexInterop
