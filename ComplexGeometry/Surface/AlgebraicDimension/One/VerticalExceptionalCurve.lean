module

import ComplexGeometry.Surface.AlgebraicDimension.One.RelativeMinimality
import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdownCurve
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdown
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Divisor.Component.ReducedMultiplicityOne
import ComplexGeometry.Surface.Normalization.ConnectedNormalization
import ComplexGeometry.Surface.Normalization.Euler
import ComplexGeometry.Surface.Normalization.SmoothNormalization

/-!
# An elliptic fibration is constant on each exceptional curve in algebraic dimension one
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E X ≤ 1)

include f ha

open scoped RiemannSphere

theorem eq_of_exceptional_curve {i : RiemannSphere → X}
    (hi : IsExceptionalCurveOfFirstKind E i) {x y : X} (hx : x ∈ range i) (hy : y ∈ range i) :
    p x = p y := by
  let := f.surjective.compactSpace f.holomorphic.continuous
  let := f.surjective.connectedSpace f.holomorphic.continuous
  obtain ⟨e,_⟩ := f.regular_genus
  have hr := ((hi.isSmoothHypersurface f.dimension).isDefiningSection).isReduced
  have hS := hr.isAnalyticHypersurface
  have hc := (hi.isCurveNormalization.connectedSpace_iff_irreducible f.dimension hS).mp
    inferInstance
  exact f.vertical_of_algebraicDimension_le_one ha hS hc hy hx

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {π : X → Y}

theorem eq_of_pointBlowdown (hπ : IsPointBlowdown E π)
    {x y : X} (h : π x = π y) : p x = p y := by
  obtain ⟨i,_,hi,_,he⟩ := hπ.exists_exceptional
  rcases (he x y).mp h with rfl|⟨hx,hy⟩
  · rfl
  exact f.eq_of_exceptional_curve ha hi hx hy

end ComplexGeometry.IsEllipticFibration
