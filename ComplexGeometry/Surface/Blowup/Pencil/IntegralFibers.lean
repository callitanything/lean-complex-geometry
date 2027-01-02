module

import ComplexGeometry.Surface.Divisor.Component.IrreduciblePrimitive
import ComplexGeometry.Surface.Blowup.Pencil.IrreducibleTransform
import ComplexGeometry.Surface.Blowup.Pencil.StrictFiber
import ComplexGeometry.Surface.Blowup.Pencil.FiberLine
import ComplexGeometry.Surface.Divisor.Component.PositiveDegreeOne
import ComplexGeometry.Surface.Divisor.Component.IrreducibleDegreeOne
import ComplexGeometry.Surface.Elliptic.Classification.FiberTest
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Elliptic.Basic
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Reduced irreducible fibers and the elliptic fibration criterion
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open Module LineCocycle

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)

include hu hp

theorem irreducible_fiber (b : RiemannSphere) :
    IsIrreducibleAnalyticSubset E (D.projection ⁻¹' {b}) := by
  obtain ⟨u,_,hn,_,_,_,_,he⟩ := D.exists_strict_member b
  obtain ⟨hr,hi⟩ := reduced_irreducible_of_degree_one hp (H.dense_nonzero hn) hu
  rw [he]
  exact irreducible_strictTransformSet e a hr hi

theorem reduced_fiber (b : RiemannSphere) :
    ((CurveDivisor.line (CurveDivisor.point b)).pullback D.holomorphic).IsReducedSection
      (fiberDivisorSection D.holomorphic b) (D.projection ⁻¹' {b}) := by
  have hz : {x | (fiberDivisorSection D.holomorphic b).val x = 0} = D.projection ⁻¹' {b} :=
    Set.ext (fiberDivisorSection_zero_iff D.holomorphic b)
  rw [← hz]
  exact isReducedSection_of_irreducible_of_intersection_one (D.fiberSection_ne b)
    (hz.symm ▸ D.irreducible_fiber hu hp b) (D.intersection_fiber_exceptional b)

theorem connected_fiber (b : RiemannSphere) :
    IsConnected (D.projection ⁻¹' {b}) := by
  have hr := D.reduced_fiber hu hp b
  have hi := D.irreducible_fiber hu hp b
  have hz : D.projection ⁻¹' {b} = {x | (fiberDivisorSection D.holomorphic b).val x = 0} :=
    (Set.ext (fiberDivisorSection_zero_iff D.holomorphic b)).symm
  rw [hz] at hr hi ⊢
  exact hr.connected_support_of_irreducible hi (finrank_eq_two e)

theorem elliptic (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1) :
    IsEllipticFibration E D.projection :=
  (isEllipticFibration_iff_arithmeticGenus_one D.holomorphic (D.connected_fiber hu hp)
    infinity (finrank_eq_two e)).mpr (D.arithmeticGenus_fiber infinity hu hk)

end ComplexGeometry.PointBlowup.PencilResolution
