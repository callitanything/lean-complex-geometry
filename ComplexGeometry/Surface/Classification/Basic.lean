module

public import ComplexGeometry.Surface.EllipticBundle.Basic
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Canonical.Ring.Order

/-!
# Surface classes defined by the first Betti number and complex geometry

These are the definitions on pp. 244–245 of *Compact Complex Surfaces*.
The elliptic curves are given by their presentations as complex tori.
Class VII includes nonminimal surfaces.
-/

public section

open Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

/-- A compact connected Hausdorff complex manifold of dimension two. -/
structure IsCompactComplexSurface : Prop where
  manifold : IsManifold 𝓘(ℂ, E) ∞ Y
  hausdorff : T2Space Y
  compact : CompactSpace Y
  connected : ConnectedSpace Y
  /-- The chart model of the surface has complex dimension two. -/
  dimension : finrank ℂ E = 2

/-- A locally trivial holomorphic elliptic bundle over an elliptic curve
with first Betti number two. -/
@[expose] def IsBiellipticSurface : Prop :=
  IsCompactComplexSurface E Y ∧ firstBettiNumber Y = 2 ∧ HasEllipticBundle E Y

/-- A locally trivial holomorphic elliptic bundle over an elliptic curve
with first Betti number three. -/
@[expose] def IsPrimaryKodairaSurface : Prop :=
  IsCompactComplexSurface E Y ∧ firstBettiNumber Y = 3 ∧ HasEllipticBundle E Y

variable [IsManifold 𝓘(ℂ, E) ∞ Y]

/-- A compact complex surface of Kodaira dimension minus infinity and first
Betti number one. -/
@[expose] def IsClassVII : Prop :=
  IsCompactComplexSurface E Y ∧ kodairaDimension E Y = ⊥ ∧ firstBettiNumber Y = 1

/-- An Enriques surface is a compact connected Hausdorff complex surface with first Betti number
zero and canonical line of order two. The surface structure includes the manifold and dimension
assumptions. -/
@[expose] def IsEnriquesSurface : Prop :=
  IsCompactComplexSurface E Y ∧ firstBettiNumber Y = 0 ∧ canonicalOrder E Y = 2

end ComplexGeometry
