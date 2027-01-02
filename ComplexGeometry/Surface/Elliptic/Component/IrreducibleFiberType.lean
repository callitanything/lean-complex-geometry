module

import ComplexGeometry.Surface.Elliptic.Component.IrreducibleLocalModel
import ComplexGeometry.Surface.Normalization.Branch.CuspUniqueness
public import ComplexGeometry.Surface.Elliptic.FiberType
public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Normalization.Branch.OrdinaryCusp
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Resolution.SingularCurvePoints

/-! # Kodaira types of one-component elliptic fibers -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open LineCocycle Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

/-- Existence of a connected compact normalization with the given genus. -/
def HasConnectedNormalizationGenus (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (S : Set X) (g : ℕ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y)
    (_ : IsManifold 𝓘(ℂ) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
    (_ : ConnectedSpace Y) (ν : Y → X), IsCurveNormalization E S ν ∧ curveGenus Y = g

/-- Existence of a genus-zero connected normalization with the given branch count. -/
def HasConnectedNormalizationBranches (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (S : Set X) (x : X) (n : ℕ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y)
    (_ : IsManifold 𝓘(ℂ) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
    (_ : ConnectedSpace Y) (ν : Y → X),
    IsCurveNormalization E S ν ∧ curveGenus Y = 0 ∧ Nat.card ↥(ν ⁻¹' {x}) = n

/-- Geometric descriptions of the three possible types with one component. -/
inductive IrreducibleFiberShape (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (S : Set X) : KodairaFiberType → Prop
  | smooth : IsSmoothHypersurface ℂ E S → HasConnectedNormalizationGenus E S 1 →
      IrreducibleFiberShape E S (.I 0)
  | node (x : X) : x ∈ S \ hypersurfaceRegularLocus E S →
      (∀ y, y ∈ S \ hypersurfaceRegularLocus E S → y = x) → IsOrdinaryDoublePointAt E S x →
      HasConnectedNormalizationBranches E S x 2 → IrreducibleFiberShape E S (.I 1)
  | cusp (x : X) : x ∈ S \ hypersurfaceRegularLocus E S →
      (∀ y, y ∈ S \ hypersurfaceRegularLocus E S → y = x) → IsOrdinaryCuspAt E S x →
      HasConnectedNormalizationBranches E S x 1 → IrreducibleFiberShape E S .II

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

private theorem smooth_disjoint_singular (d : finrank ℂ E = 2) {S : Set X}
    (ha : IsAnalyticHypersurface E S) (hs : IsSmoothHypersurface ℂ E S)
    {x : X} (hx : x ∈ S \ hypersurfaceRegularLocus E S) : False :=
  hx.2 ((ha.slice_iff_mem_regularLocus d hx.1).mp (hs.slice x hx.1))

/-- The three one-component geometric types are mutually exclusive. -/
theorem irreducibleFiberShape_unique (d : finrank ℂ E = 2) {S : Set X}
    (ha : IsAnalyticHypersurface E S) {a b : KodairaFiberType}
    (ha' : IrreducibleFiberShape E S a) (hb' : IrreducibleFiberShape E S b) : a = b := by
  cases ha' with
  | smooth hs _ =>
    cases hb' with
    | smooth => rfl
    | node x hx _ _ _ => exact (smooth_disjoint_singular d ha hs hx).elim
    | cusp x hx _ _ _ => exact (smooth_disjoint_singular d ha hs hx).elim
  | node x hx hu hn _ =>
    cases hb' with
    | smooth hs _ => exact (smooth_disjoint_singular d ha hs hx).elim
    | node => rfl
    | cusp y hy _ hc _ =>
      have he := hu y hy
      subst y
      exact (hc.not_node hn).elim
  | cusp x hx hu hc _ =>
    cases hb' with
    | smooth hs _ => exact (smooth_disjoint_singular d ha hs hx).elim
    | node y hy _ hn _ =>
      have he := hu y hy
      subst y
      exact (hc.not_node hn).elim
    | cusp => rfl

namespace IsEllipticFibration

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

/-- A one-component elliptic fiber has exactly one of the types I₀, I₁, II. -/
theorem sole_component_unique_type
    [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))] :
    ∃! ty : KodairaFiberType, IrreducibleFiberShape E (p ⁻¹' {b}) ty := by
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  have ha : IsAnalyticHypersurface E (p ⁻¹' {b}) := by
    rw [← fiberDivisor_support f.holomorphic b]
    exact D.hypersurface
  obtain ⟨Y,_,_,_,_,_,_,ν,hν,hcases⟩ := f.exists_sole_component_normalization_local_models b
  have huniq {ty₁ ty₂ : KodairaFiberType} (ha' : IrreducibleFiberShape E (p ⁻¹' {b}) ty₁)
      (hb' : IrreducibleFiberShape E (p ⁻¹' {b}) ty₂) : ty₁ = ty₂ :=
    irreducibleFiberShape_unique f.dimension ha ha' hb'
  rcases hcases with ⟨hs,hg⟩ | ⟨hg,x,⟨hx,_,hu,hcase⟩,_⟩
  · have hnorm : HasConnectedNormalizationGenus E (p ⁻¹' {b}) 1 :=
      ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ν,hν,hg⟩
    refine ⟨.I 0,.smooth hs hnorm,?_⟩
    intro other ho
    exact huniq ho (.smooth hs hnorm)
  · rcases hcase with ⟨hc,hcusp⟩ | ⟨hc,hnode⟩
    · have hnorm : HasConnectedNormalizationBranches E (p ⁻¹' {b}) x 1 :=
        ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ν,hν,hg,hc⟩
      refine ⟨.II,.cusp x hx hu hcusp hnorm,?_⟩
      intro other ho
      exact huniq ho (.cusp x hx hu hcusp hnorm)
    · have hnorm : HasConnectedNormalizationBranches E (p ⁻¹' {b}) x 2 :=
        ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ν,hν,hg,hc⟩
      refine ⟨.I 1,.node x hx hu hnode hnorm,?_⟩
      intro other ho
      exact huniq ho (.node x hx hu hnode hnorm)

end IsEllipticFibration

end ComplexGeometry
