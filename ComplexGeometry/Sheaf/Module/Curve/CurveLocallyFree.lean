module

public import ComplexGeometry.Sheaf.Module.Curve.CurveFreeTuple
public import ComplexGeometry.Sheaf.Module.Rank.FreeTupleCover

/-!
# A criterion for local freeness on a smooth curve
-/

public section

open Filter Function Set TopologicalSpace IsManifold CategoryTheory
open Oka.Transfer Oka.Stein.Thickening
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace HolomorphicModule

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ∞ X] [T2Space X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ X)}
  {U V : Opens X} {x : X}

/-- A coherent holomorphic module on a smooth curve is locally free
if it has no nonzero global section supported at a point. -/
theorem isLocallyFree_of_hasNoPointSections (hc : IsCoherent N)
    (h : HasNoPointSections N) : N.IsLocallyFree := by
  exact isLocallyFree_of_freeTuples (exists_freeTuple_of_hasNoPointSections hc h)

end HolomorphicModule

end ComplexGeometry
