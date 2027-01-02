module

import ComplexGeometry.Surface.Divisor.Component.ReducedMultiplicityOne
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
import ComplexGeometry.Surface.AlgebraicDimension.One.FiberGenus
import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
import ComplexGeometry.Surface.Normalization.ConnectedNormalization
import ComplexGeometry.Surface.Normalization.Euler
import ComplexGeometry.Surface.Normalization.SmoothNormalization

/-!
# Vertical curves and the relative minimality hypothesis in the canonical bundle formula
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : X → B}

namespace IsEllipticFibration

variable (h : IsEllipticFibration E p) (ha : algebraicDimension E X ≤ 1)

include h ha

/-- An irreducible curve meeting a fiber is contained in that fiber. -/
theorem vertical_of_algebraicDimension_le_one {S : Set X}
    (hS : IsAnalyticHypersurface E S) (hi : IsIrreducibleAnalyticSubset E S)
    {x : X} (hx : x ∈ S) : S ⊆ p ⁻¹' {p x} := by
  have hp := h.holomorphic
  have D := isCompactDivisor_of_connected_fibers hp (p x) h.proper h.connected
  have hr := hS.isReduced_reducedSection
  by_contra hn
  have hf := D.finite_commonZeros_of_irreducible h.dimension hr hi (by
    intro hz
    exact hn fun y hy ↦ (fiberDivisorSection_zero_iff hp (p x) y).mp (hz hy))
  have he := degree_fiber_eq_zero_of_algebraicDimension_le_one hp (p x) ha h.connected
    h.dimension hS.reducedLine
  rw [D.degree_eq_intersectionNumber,intersectionNumber_comm] at he
  have hzero := (intersectionNumber_eq_zero_iff h.dimension D.dense hf).mp he
  exact Set.notMem_empty x (hzero ▸
    (show x ∈ commonZeros (fiberDivisorSection hp (p x)) hS.reducedSection from
      ⟨(fiberDivisorSection_zero_iff hp (p x) x).mpr rfl,(hr.eq_zero_iff x).mpr hx⟩))

open RiemannSphere
open scoped RiemannSphere

/-- Every exceptional curve is vertical, so relative minimality here
is equivalent to minimality of the total surface. -/
theorem isRelativelyMinimal_iff_of_algebraicDimension_le_one :
    IsRelativelyMinimal E p ↔ IsMinimalSurface E X := by
  refine ⟨fun hm ↦ ⟨inferInstance,h.dimension,fun i hi ↦ ?_⟩,fun hm ↦ hm.isRelativelyMinimal p⟩
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,h.dimension])
  have hr := ((hi.isSmoothHypersurface h.dimension).isDefiningSection).isReduced
  have hS := hr.isAnalyticHypersurface
  have hc := (hi.isCurveNormalization.connectedSpace_iff_irreducible h.dimension hS).mp
    inferInstance
  have hv := h.vertical_of_algebraicDimension_le_one ha hS hc (mem_range_self infinity)
  exact hm i hi (p (i infinity)) (fun y ↦ hv (mem_range_self y))

end IsEllipticFibration

end ComplexGeometry
