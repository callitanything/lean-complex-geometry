module

import ComplexGeometry.Surface.Elliptic.Adjunction.FiberAdjointTorsion
import ComplexGeometry.Surface.Elliptic.Nodal.NodalAdjointTrivial
import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberExtension
import ComplexGeometry.Surface.Normalization.FiniteNormalization
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Divisor.Connected.NontrivialDivisorLine
import ComplexGeometry.Surface.Elliptic.Adjunction.AdjointOrder
import ComplexGeometry.Surface.Elliptic.Adjunction.SmoothFiberOrder
import ComplexGeometry.Surface.Elliptic.Multiple.ReducedMultipleFiber
import ComplexGeometry.Surface.Fibration.Divisor.FiberFactorDegree
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma
import ComplexGeometry.Surface.Normalization.Euler

/-!
# The geometric coefficient of a multiple fiber of a relatively minimal surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [CompactSpace X] (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor
namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] (d : finrank ℂ E = 2)
  {κ : Type*} (A : LineCocycle ℂ B κ)
  {n : ℕ} {f : (D.primitiveLine.power n).Hom ((A.pullback hp).homLine (canonicalLine E X))}
  (hf : ∀ x, p x = b → f.val x ≠ 0)
  (hmin : IsRelativelyMinimal E p)

open CategoryTheory

include hc hf d hmin

theorem trivial_adjoint_of_multiple_factor (hm : 1 < D.multiplicity) :
    Nonempty (divisorStructureModule D.primitiveSection ≅
      divisorModule D.primitiveSection ((canonicalLine E X).tensor D.primitiveLine)) := by
  have hk := D.degree_canonical_of_fiber_factor hp b hc d A hf
  have hr := D.primitive_isReduced_of_multiple hp b hc d hmin hk hm
  obtain ⟨Y,tY,cY,mY,hY,kY,i,hi⟩ := hr.isAnalyticHypersurface.exists_compact_normalization d
  have he := D.extendsEqualValues_of_multiple hp b hc d hmin hk hm hi
  have ht := D.adjoint_pullback_torsion hp b A hf hi.holomorphic
    (fun y ↦ show p (i y) = b from hi.mem y) (by omega)
  exact hi.trivial_adjoint_of_genus_one d hr he ht D.primitiveDivisor (hc b)
    (D.fiber_primitive_numericallyConnected hp b d (hc b))
    (D.primitive_genus_of_fiber_factor hp b hc d A hf)
    (D.adjoint_component_degree hp b hc d A hf)

/-- The exponent of a factor of the canonical line along a fiber is determined
modulo the geometric multiplicity, without a bound on the exponent. -/
theorem multiplicity_dvd_of_fiber_factor : D.multiplicity ∣ n + 1 := by
  have hpos := D.multiplicity_pos (connected_fiber_support hp b (hc b)).nonempty
  by_cases hm : 1 < D.multiplicity
  · apply D.multiplicity_dvd_of_adjoint hp b hp.continuous.isProperMap hc d A hf
    intro hz
    apply ((D.primitiveDivisor.finrank_zero_iff_not_trivial d _
      (D.fiber_primitive_numericallyConnected hp b d (hc b))
      (D.adjoint_component_degree hp b hc d A hf)).mp hz)
    exact D.trivial_adjoint_of_multiple_factor hp b hc d A hf hmin hm
  · rw [show D.multiplicity = 1 by omega]
    exact one_dvd _

/-- For a vertical factorization of the canonical line near the fiber, the
least nonnegative exponent equals the multiplicity minus one. -/
theorem coefficient_of_fiber_factor (hn : n < D.multiplicity) : n + 1 = D.multiplicity :=
  le_antisymm hn (Nat.le_of_dvd (Nat.succ_pos _)
    (D.multiplicity_dvd_of_fiber_factor hp b hc d A hf hmin))

end LineCocycle.IsCompactDivisor

end ComplexGeometry
