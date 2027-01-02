module

import ComplexGeometry.Surface.Blowup.Pencil.IntegralFibers
import ComplexGeometry.Surface.ProjectivePlane.TransversePencil
import ComplexGeometry.Surface.Intersection.IsotropicPencil
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Elliptic.Basic
import ComplexGeometry.Surface.Blowup.Pencil.FiberLine
import ComplexGeometry.Surface.Blowup.Pencil.Members

/-!
# Resolving a genus one pencil of square one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup

open Module LineCocycle

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  (e : E ≃L[ℂ] ℂ × ℂ)
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (h₂ : finrank ℂ H.sections = 2)

include hu hk hp h₂ in
/-- The point and generators are chosen on the original surface. All
members, including the singular ones, are reduced and irreducible. -/
theorem exists_resolved_elliptic_pencil :
    ∃ (a : M) (s t : H.sections) (D : PencilResolution e a s t),
      s ≠ 0 ∧ (∀ c : ℂ, t ≠ c • s) ∧ commonZeros s t = {a} ∧
      IsEllipticFibration E D.projection ∧
      (∃ j : RiemannSphere → PointBlowup e a, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j ∧
      D.projection ∘ j = id ∧ range j = range (exceptional e a)) ∧
      ∀ b : RiemannSphere, IsIrreducibleAnalyticSubset E (D.projection ⁻¹' {b}) ∧
        ((CurveDivisor.line (CurveDivisor.point b)).pullback D.holomorphic).IsReducedSection
      (fiberDivisorSection D.holomorphic b) (D.projection ⁻¹' {b}) ∧
        arithmeticGenus (fiberDivisorSection D.holomorphic b) = 1 := by
  obtain ⟨t,s,hs,ht⟩ := exists_independent_sections_of_one_lt_finrank
    (show 1 < finrank ℂ H.sections by omega)
  obtain ⟨a,hz,hi⟩ := exists_unique_transverse_of_degree_one hu hp hs ht
  obtain ⟨D⟩ := nonempty_pencilResolution e a s t hu hz hi
  exact ⟨a,s,t,D,hs,ht,hz,D.elliptic hu hp hk,D.exists_exceptional_section,
    fun b ↦ ⟨D.irreducible_fiber hu hp b,D.reduced_fiber hu hp b,
      D.arithmeticGenus_fiber b hu hk⟩⟩

end ComplexGeometry.PointBlowup
