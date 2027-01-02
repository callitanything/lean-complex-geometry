module

import ComplexGeometry.Sheaf.HolomorphicDeRham.LocalFrame
import ComplexGeometry.Sheaf.Module.Hom.Frame
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Cotangent
public import ComplexGeometry.Sheaf.Module.Hom.Basic
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames

/-!
# The sheaf of holomorphic vector fields

The tangent sheaf is the dual of the sheaf of holomorphic one-forms. Results on duals of
modules with local frames apply to it directly.
-/

@[expose] public noncomputable section

open Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- The sheaf of holomorphic vector fields, as the dual of the sheaf of one-forms. -/
def tangentSheaf : SheafOfModules.{0} (holomorphicStructureSheaf E X) :=
  moduleDual (HolomorphicDeRham.cotangent E X)

/-- The tangent sheaf has local frames of the dimension of the manifold. -/
theorem hasLocalFrames_tangentSheaf :
    HolomorphicModule.HasLocalFrames (tangentSheaf E X) (finrank ℂ E) :=
  (HolomorphicDeRham.hasLocalFrames E X).moduleDual

end ComplexGeometry
