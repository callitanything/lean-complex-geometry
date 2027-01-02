module

import ComplexGeometry.LineBundle.Sheaf.RecoverFrame
import ComplexGeometry.Sheaf.Module.Coordinates.FrameTuple
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# Local frames of a line bundle

The module of sections of a line bundle has local frames of rank one.

The base lies in `Type` because `L.moduleSheaf` uses the holomorphic structure sheaf
with rings in universe zero. The chart model and the index type may be larger.
-/

public noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (L : LineCocycle E X ι)

/-- The local trivializations of `L` give rank-one frames for its sheaf of holomorphic sections. -/
theorem hasLocalFrames : HolomorphicModule.HasLocalFrames L.moduleSheaf 1 := fun x ↦
  ⟨L.domain (L.indexAt x),L.mem_domain x,_,(L.frameCover.basis (L.indexAt x)).isFreeTuple⟩

end ComplexGeometry.LineCocycle
