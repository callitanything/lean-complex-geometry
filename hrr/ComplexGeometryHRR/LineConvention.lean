module

public import ComplexGeometryHRR.LineSignValue
public import ComplexGeometryHRR.CocycleChern

@[expose] public section

open CategoryTheory AtiyahSinger ComplexGeometry ComplexGeometry.Singular
namespace IndexInterop

variable {E ι : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (L : LineCocycle E X ι)

theorem index_chern_euler : indexChern L = -L.eulerClass := by
  rw [cocycle_euler, line_sign_value, neg_one_zsmul]

theorem index_chern_lift [T2Space X] [ParacompactSpace X] [ConnectedSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] :
    indexChern L = L.firstChernLift := by
  rw [cocycle_chern, line_sign_value, neg_neg, one_smul]

end IndexInterop
