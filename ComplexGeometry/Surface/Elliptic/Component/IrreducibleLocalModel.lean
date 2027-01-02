module

import ComplexGeometry.Surface.Normalization.Branch.GenusOneModels
import ComplexGeometry.Surface.Elliptic.Component.IrreducibleFiber
public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Normalization.Branch.OrdinaryCusp
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection

/-! # Local models of irreducible elliptic fibers -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.IsEllipticFibration
open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

/-- The unique singularity of a one-component elliptic fiber has either the
standard cusp model or the standard node model. -/
theorem sole_component_normalization_local_models
    [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))]
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
    [T2Space Y] [ConnectedSpace Y] {ν : Y → X}
    (hν : IsCurveNormalization E (p ⁻¹' {b}) ν) :
    (IsSmoothHypersurface ℂ E (p ⁻¹' {b}) ∧ curveGenus Y = 1) ∨
    (curveGenus Y = 0 ∧ ∃! x,
      x ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) ∧ hν.delta x = 1 ∧
      (∀ y, y ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) → y = x) ∧
      (Nat.card ↥(ν ⁻¹' {x}) = 1 ∧ IsOrdinaryCuspAt E (p ⁻¹' {b}) x ∨
       Nat.card ↥(ν ⁻¹' {x}) = 2 ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x)) := by
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  have he := f.sole_component_eq_fiber b i
  have hr : (D.component i).reducedLine.IsReducedSection
      (D.component i).reducedSection (p ⁻¹' {b}) :=
    he ▸ (D.component i).isReduced_reducedSection
  exact hν.genus_one_local_models f.dimension hr (f.sole_component_arithmetic_genus_one b i)

/-- A one-component elliptic fiber admits a connected normalization with
smooth, nodal, or cuspidal reduced support. -/
theorem exists_sole_component_normalization_local_models
    [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))] :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y)
      (_ : IsManifold 𝓘(ℂ) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (ν : Y → X),
      ∃ hν : IsCurveNormalization E (p ⁻¹' {b}) ν,
        (IsSmoothHypersurface ℂ E (p ⁻¹' {b}) ∧ curveGenus Y = 1) ∨
        (curveGenus Y = 0 ∧ ∃! x,
          x ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) ∧ hν.delta x = 1 ∧
          (∀ y, y ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) → y = x) ∧
          (Nat.card ↥(ν ⁻¹' {x}) = 1 ∧ IsOrdinaryCuspAt E (p ⁻¹' {b}) x ∨
           Nat.card ↥(ν ⁻¹' {x}) = 2 ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x)) := by
  obtain ⟨Y,_,_,_,_,_,_,ν,hν,_⟩ := f.exists_sole_component_normalization b
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  obtain ⟨x,hx⟩ := f.surjective b
  have hz : (fiberDivisorSection f.holomorphic b).val x = 0 := by
    have : x ∈ {y | (fiberDivisorSection f.holomorphic b).val y = 0} := by
      rw [fiberDivisor_support]; exact hx
    exact this
  obtain ⟨i,_⟩ := D.exists_component hz
  exact ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    ν,hν,f.sole_component_normalization_local_models b i hν⟩

end ComplexGeometry.IsEllipticFibration
