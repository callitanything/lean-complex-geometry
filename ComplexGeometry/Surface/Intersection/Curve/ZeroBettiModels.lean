module

import ComplexGeometry.Surface.Normalization.IrreducibleGenus
import ComplexGeometry.Surface.Normalization.Branch.GenusOneModels
import ComplexGeometry.Surface.Intersection.Curve.ZeroBettiSingular
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface
public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Surface.Normalization.Branch.OrdinaryCusp
public import ComplexGeometry.Topology.Betti.Basic

/-! # Local models of curves when the second Betti number vanishes -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open LineCocycle Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
  {S : Set X} (hS : IsAnalyticHypersurface E S) (hi : IsIrreducibleAnalyticSubset E S)

include d hb hS hi in
/-- An irreducible curve has a connected normalization and is smooth, nodal, or cuspidal. -/
theorem IsAnalyticHypersurface.exists_normalization_local_models_of_bettiNumber_eq_zero :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y)
      (_ : IsManifold 𝓘(ℂ) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (ν : Y → X), ∃ hν : IsCurveNormalization E S ν,
        (IsSmoothHypersurface ℂ E S ∧ curveGenus Y = 1) ∨
        (curveGenus Y = 0 ∧ ∃! x,
          x ∈ S \ hypersurfaceRegularLocus E S ∧ hν.delta x = 1 ∧
          (∀ y, y ∈ S \ hypersurfaceRegularLocus E S → y = x) ∧
          (Nat.card ↥(ν ⁻¹' {x}) = 1 ∧ IsOrdinaryCuspAt E S x ∨
           Nat.card ↥(ν ⁻¹' {x}) = 2 ∧ IsOrdinaryDoublePointAt E S x)) := by
  obtain ⟨Y,_,_,_,_,_,_,ν,hν⟩ := hS.isReduced_reducedSection.exists_connected_normalization d hi
  have hg := hS.arithmeticGenus_eq_one_of_bettiNumber_eq_zero d hb
  exact ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    ν,hν,hν.genus_one_local_models d hS.isReduced_reducedSection hg⟩
end ComplexGeometry
