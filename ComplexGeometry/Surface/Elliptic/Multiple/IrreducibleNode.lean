module

import ComplexGeometry.Surface.Elliptic.Component.IrreducibleFiber
import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberExtension
public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
public import ComplexGeometry.Curve.Normalization.LocalDefect
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Component.GenusOneMultiplicity
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Normalization.DeltaInvariant
import ComplexGeometry.Surface.Normalization.TotalDelta

/-! # Singular irreducible multiple fibers -/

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

/-- A singular one-component multiple fiber has two branches and a node. -/
theorem sole_component_multiple_singular_node
    [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))]
    (hm : IsRelativelyMinimal E p)
    (hmult : let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
      let := D.finite.fintype
      1 < D.multiplicity)
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
    [T2Space Y] [ConnectedSpace Y] {ν : Y → X}
    (hν : IsCurveNormalization E (p ⁻¹' {b}) ν)
    (hs : ¬IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    curveGenus Y = 0 ∧ ∃! x,
      x ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) ∧ hν.delta x = 1 ∧
      (∀ y, y ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) → y = x) ∧
      Nat.card ↥(ν ⁻¹' {x}) = 2 ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let : CompactSpace Y := hν.compactSpace
  let : CompactSpace B := f.surjective.compactSpace f.holomorphic.continuous
  have hp : IsPreconnected (univ : Set B) :=
    f.surjective.range_eq ▸ isPreconnected_range f.holomorphic.continuous
  let : PreconnectedSpace B := ⟨hp⟩
  let : ConnectedSpace B := ⟨f.nonempty⟩
  obtain ⟨e,c,hc,_,hg⟩ := f.exists_regularFiber
  have hcan := D.canonical_degree_of_genus_one f.holomorphic b f.connected f.dimension e c hc hg
  have he := D.extendsEqualValues_of_multiple f.holomorphic b f.connected f.dimension hm hcan hmult hν
  rcases f.sole_component_normalization_alternatives b i hν with ⟨hh,_⟩ | ⟨hg,x,⟨hx,hd,hu,ht⟩,_⟩
  · exact (hs hh).elim
  · have ha : IsAnalyticHypersurface E (p ⁻¹' {b}) := by
      rw [← fiberDivisor_support f.holomorphic b]
      exact D.hypersurface
    let : FiniteDimensional ℂ (hν.defect x) := hν.finiteDimensional_defect f.dimension ha x
    have hcard : Nat.card ↥(ν ⁻¹' {x}) = 2 := by
      have heq := (hν.card_eq_delta_add_one_iff hx.1).mpr (he x)
      omega
    refine ⟨hg,x,⟨hx,hd,hu,hcard,?_⟩,?_⟩
    · rcases ht with hc | ⟨_,hn⟩
      · omega
      · exact hn
    · intro y hy
      exact hu y hy.1

end ComplexGeometry.IsEllipticFibration
