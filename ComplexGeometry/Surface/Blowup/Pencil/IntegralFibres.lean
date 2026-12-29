module

public import ComplexGeometry.Surface.Divisor.Component.IrreduciblePrimitive
public import ComplexGeometry.Surface.Blowup.Pencil.IrreducibleTransform
public import ComplexGeometry.Surface.Blowup.Pencil.StrictFibre
public import ComplexGeometry.Surface.Blowup.Pencil.FibreLine
public import ComplexGeometry.Surface.Divisor.Component.PositiveDegreeOne
public import ComplexGeometry.Surface.Divisor.Component.IrreducibleDegreeOne
public import ComplexGeometry.Surface.Elliptic.Classification.FibreTest

/-!
# Reduced irreducible fibres and the elliptic fibration criterion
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

theorem irreducible_fibre (b : RiemannSphere) :
    IsIrreducibleAnalyticSubset E (D.projection ⁻¹' {b}) := by
  obtain ⟨u,_,hn,_,_,_,_,he⟩ := D.exists_strict_member b
  obtain ⟨hr,hi⟩ := reduced_irreducible_of_degree_one hp (H.dense_nonzero hn) hu
  rw [he]
  exact irreducible_strictTransformSet e a hr hi

theorem reduced_fibre (b : RiemannSphere) :
    ((CurveDivisor.line (CurveDivisor.point b)).pullback D.holomorphic).IsReducedSection
      (fibreDivisorSection D.holomorphic b) (D.projection ⁻¹' {b}) := by
  have hz : {x | (fibreDivisorSection D.holomorphic b).val x = 0} = D.projection ⁻¹' {b} :=
    Set.ext (fibreDivisorSection_zero_iff D.holomorphic b)
  rw [← hz]
  exact isReducedSection_of_irreducible_of_intersection_one (D.fibreSection_ne b)
    (hz.symm ▸ D.irreducible_fibre hu hp b) (D.intersection_fibre_exceptional b)

theorem connected_fibre (b : RiemannSphere) :
    IsConnected (D.projection ⁻¹' {b}) := by
  have hr := D.reduced_fibre hu hp b
  have hi := D.irreducible_fibre hu hp b
  have hz : D.projection ⁻¹' {b} = {x | (fibreDivisorSection D.holomorphic b).val x = 0} :=
    (Set.ext (fibreDivisorSection_zero_iff D.holomorphic b)).symm
  rw [hz] at hr hi ⊢
  exact hr.connected_support_of_irreducible hi (finrank_eq_two e)

theorem elliptic (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1) :
    IsEllipticFibration E D.projection :=
  (isEllipticFibration_iff_arithmeticGenus_one D.holomorphic (D.connected_fibre hu hp)
    infinity (finrank_eq_two e)).mpr (D.arithmeticGenus_fibre infinity hu hk)

end ComplexGeometry.PointBlowup.PencilResolution
