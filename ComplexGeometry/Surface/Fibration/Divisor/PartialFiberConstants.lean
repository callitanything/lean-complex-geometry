module

import ComplexGeometry.Divisor.Structure.ThickeningConstants
import ComplexGeometry.Surface.Fibration.Divisor.FiberNormalSections
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Divisor.Structure.DivisorModuleIso
import ComplexGeometry.Surface.Divisor.Connected.ConnectedDivisorSections
import ComplexGeometry.Surface.Divisor.Connected.NumericallyConnectedUnit
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma

/-!
# Functions on the successive multiples up to the full fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor
namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]

open Module

variable (d : finrank ℂ E = 2)

include hpr hc d

theorem subsingleton_normalPower {k : ℤ} (hk : ¬ (D.multiplicity : ℤ) ∣ k) :
    Subsingleton (moduleCohomology
      (divisorModule D.primitiveSection (D.primitiveLine.power k)) 0) := by
  have hn := D.fiber_primitive_numericallyConnected hp b d (hc b)
  have H := isDivisorLine_divisorModule (D.primitiveLine.power k) D.primitiveSection
  let := hn.finiteDimensional D.primitiveDivisor d H
    (fun j ↦ (D.normalPower_multidegree_eq_zero hp b d (hc b).nonempty k j).le)
  have hz := D.finrank_normalPower hp b hpr hc d k
  rw [ite_eq_right hk] at hz
  exact not_nontrivial_iff_subsingleton.mp (mt finrank_pos_iff.mpr (not_lt.mpr hz.le))

theorem finrank_primitive_multiple (r : ℕ) (hr : 0 < r) (hm : r ≤ D.multiplicity) :
    finrank ℂ (moduleCohomology (divisorStructureModule
      (D.primitiveLine.powSection D.primitiveSection r)) 0) = 1 := by
  have hn := D.fiber_primitive_numericallyConnected hp b d (hc b)
  refine finrank_divisorStructure_powSection _ D.primitiveDivisor.dense hn.1 r hr
    (hn.finrank_structure D.primitiveDivisor d) ?_
  intro j hj hjr
  apply D.subsingleton_normalPower hp b hpr hc d
  rw [dvd_neg,Int.natCast_dvd_natCast]
  intro h
  exact (not_le.mpr (lt_of_lt_of_le hjr hm)) (Nat.le_of_dvd hj h)

include D in
theorem finrank_full_fiber :
    finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 0) = 1 := by
  obtain ⟨e,he⟩ := D.exists_iso_primitive_pow
  have hn := D.multiplicity_pos (connected_fiber_support hp b (hc b)).nonempty
  exact (moduleCohomologyEquiv 0 (divisorModuleIsoOfEquation e he
    (LineCocycle.trivial E X))).finrank_eq.trans
      (D.finrank_primitive_multiple hp b hpr hc d _ hn le_rfl)

end LineCocycle.IsCompactDivisor

end ComplexGeometry
