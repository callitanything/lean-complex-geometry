module

import ComplexGeometry.Curve.NoMaps
import ComplexGeometry.Torus.Basic
import ComplexGeometry.Manifold.Meromorphic.CoverDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Kodaira.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Elliptic fibrations and primary covers in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  (ha : algebraicDimension E X = 0)

include ha

theorem not_isEllipticSurface_of_algebraicDimension_zero : ¬ IsEllipticSurface E X := by
  rintro ⟨_,B,t,c,m,hT,hC,hB,hn,p,hp⟩
  exact not_surjective_to_curve_of_algebraicDimension_zero ha hp.holomorphic hp.surjective

theorem not_hasEllipticBundle_of_algebraicDimension_zero : ¬ HasEllipticBundle E X := by
  rintro ⟨B,F,hB,hF,hb,hf,p,hp⟩
  let : CompactSpace (AddAction.orbitRel.Quotient B ℂ) := compactSpace_complexTorus B
  exact not_surjective_to_curve_of_algebraicDimension_zero ha hp.1 hp.2.1

/-- The primary surface in a Kodaira cover has a projection
onto an elliptic curve. This also excludes the secondary case. -/
theorem not_isKodairaSurface_of_algebraicDimension_zero : ¬ IsKodairaSurface E X := by
  intro h
  have := h.surface.hausdorff
  obtain ⟨Y,t,c,p,hY,hp,_⟩ := h.exists_primaryCover
  have := hY.1.hausdorff
  have := hY.1.manifold
  have := hY.1.compact
  have := hY.1.connected
  have hY' := (algebraicDimension_eq_of_compact_localDiffeomorph hp).trans ha
  exact not_hasEllipticBundle_of_algebraicDimension_zero hY' hY.2.2

end ComplexGeometry
