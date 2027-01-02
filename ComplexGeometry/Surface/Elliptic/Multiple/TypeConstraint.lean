module

public import ComplexGeometry.Surface.Elliptic.Component.SmallFiberType
import ComplexGeometry.Curve.Branch.LocalModelIncompatibility
import ComplexGeometry.Surface.Elliptic.Component.GenusOneMultiplicity
import ComplexGeometry.Surface.Elliptic.Multiple.ReducedMultipleFiber
import ComplexGeometry.Surface.Elliptic.Multiple.ReducibleLocalModels
import ComplexGeometry.Surface.Elliptic.Nodal.MultipleFiberNodes
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Normalization.Branch.CuspUniqueness
import ComplexGeometry.Surface.Resolution.SingularCurvePoints

/-! # Types of multiple elliptic fibers -/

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

/-- The primitive weights of a multiple fiber are all one. -/
theorem multiple_primitive_weight_one (hm : IsRelativelyMinimal E p)
    (hmult : let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
      let := D.finite.fintype
      1 < D.multiplicity) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    ∀ i, D.primitiveWeight i = 1 := by
  classical
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  let : CompactSpace B := f.surjective.compactSpace f.holomorphic.continuous
  have hp : IsPreconnected (univ : Set B) := f.surjective.range_eq ▸ isPreconnected_range f.holomorphic.continuous
  let : PreconnectedSpace B := ⟨hp⟩
  let : ConnectedSpace B := ⟨f.nonempty⟩
  obtain ⟨e,c,hc,_,hg⟩ := f.exists_regularFiber
  have hcan := D.canonical_degree_of_genus_one f.holomorphic b f.connected f.dimension e c hc hg
  intro i
  exact D.primitiveWeight_eq_one_of_multiple f.holomorphic b f.connected f.dimension hm hcan hmult i

/-- An irreducible multiple fiber has smooth or nodal type. -/
theorem multiple_irreducible_type (hm : IsRelativelyMinimal E p)
    (hmult : let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
      let := D.finite.fintype
      1 < D.multiplicity) {ty : KodairaFiberType}
    (hshape : IrreducibleFiberShape E (p ⁻¹' {b}) ty) : ∃ n, ty = .I n := by
  cases hshape with
  | smooth => exact ⟨0,rfl⟩
  | node => exact ⟨1,rfl⟩
  | cusp x hx _ hcusp _ =>
    classical
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let : CompactSpace B := f.surjective.compactSpace f.holomorphic.continuous
    have hp : IsPreconnected (univ : Set B) := f.surjective.range_eq ▸ isPreconnected_range f.holomorphic.continuous
    let : PreconnectedSpace B := ⟨hp⟩
    let : ConnectedSpace B := ⟨f.nonempty⟩
    obtain ⟨e,c,hc,_,hg⟩ := f.exists_regularFiber
    have ha : IsAnalyticHypersurface E (p ⁻¹' {b}) := by
      rw [← fiberDivisor_support f.holomorphic b]
      exact D.hypersurface
    rcases D.smooth_or_node_of_genus_one f.holomorphic b f.connected hm hmult e c hc hg hx.1 with hs | hn
    · exact (hx.2 ((ha.slice_iff_mem_regularLocus f.dimension hx.1).mp hs)).elim
    · exact (hcusp.not_node hn).elim

/-- A reducible multiple fiber with a small local model is of cyclic type. -/
theorem multiple_small_type (hm : IsRelativelyMinimal E p)
    (hmult : let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
      let := D.finite.fintype
      1 < D.multiplicity) {ty : KodairaFiberType}
    (hshape : SmallReducibleFiberShape E (p ⁻¹' {b})
      ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) (fun a ↦ a.val) ty) :
    ∃ n, ty = .I n := by
  cases hshape with
  | twoNodes => exact ⟨2,rfl⟩
  | threeNodes => exact ⟨3,rfl⟩
  | twoTangent i j x q hij _ _ _ hset _ hq hq0 hform =>
    have hx : x ∈ i.val ∩ j.val := by rw [hset]; simp
    exact (not_node_of_tacnode hq hq0 hform
      (f.multiple_common_component_point_node b hm hmult i j hij x hx.1 hx.2)).elim
  | threeLines i j k x q hij _ _ _ _ _ hijx _ _ _ hq hq0 hform =>
    have hx : x ∈ i.val ∩ j.val := by rw [hijx]; simp
    exact (not_node_of_three_lines hq hq0 hform
      (f.multiple_common_component_point_node b hm hmult i j hij x hx.1 hx.2)).elim

/-- A multiple fiber with a large graph is of cyclic type. -/
theorem multiple_large_type (hm : IsRelativelyMinimal E p)
    (hmult : let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
      let := D.finite.fintype
      1 < D.multiplicity) (kind : IntersectionMatrix.LargeGraphKind)
    (hshape : let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
      let := D.finite.fintype
      IntersectionMatrix.LargeGraphShape
        (curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0})
        D.primitiveWeight kind) :
    ∃ n, kind.toKodairaFiberType = .I n := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let := D.finite.fintype
  obtain ⟨_,⟨i,hi⟩,_⟩ := hshape
  have hw := f.multiple_primitive_weight_one b hm hmult i
  rw [hw] at hi
  cases kind with
  | cycle n => exact ⟨n,rfl⟩
  | star n => simp [IntersectionMatrix.LargeGraphKind.maximumWeight] at hi
  | ivStar => simp [IntersectionMatrix.LargeGraphKind.maximumWeight] at hi
  | iiiStar => simp [IntersectionMatrix.LargeGraphKind.maximumWeight] at hi
  | iiStar => simp [IntersectionMatrix.LargeGraphKind.maximumWeight] at hi

end ComplexGeometry.IsEllipticFibration
