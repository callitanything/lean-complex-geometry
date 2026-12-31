module

public import ComplexGeometry.LineBundle.Sheaf.RecoverFrame
public import ComplexGeometry.Sheaf.Module.Coordinates.FrameTuple
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames

/-!
# Local frames of a line bundle

The module of sections of a line bundle has local frames of rank one.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (L : LineCocycle E X ι)

theorem hasLocalFrames : HolomorphicModule.HasLocalFrames L.moduleSheaf 1 := fun x ↦
  ⟨L.domain (L.indexAt x),L.mem_domain x,_,(L.frameCover.basis (L.indexAt x)).isFreeTuple⟩

end ComplexGeometry.LineCocycle
