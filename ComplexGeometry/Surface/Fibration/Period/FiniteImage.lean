module

import ComplexGeometry.Surface.Fibration.Period.Rigidity
import ComplexGeometry.Surface.Fibration.Period.MarkedCoordinates
import ComplexGeometry.Topology.Cohomology.Rational.PeriodStabilizer
public import ComplexGeometry.Topology.FiberBundle.Transport.ReturnHomotopy
import ComplexGeometry.Topology.PointReplacement.IntegralCollapse
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.Period.MarkedArea
import ComplexGeometry.Curve.Period.TopDimension
import ComplexGeometry.Manifold.Topology.CompactHomology
import ComplexGeometry.Surface.Fibration.Period.Equations
import ComplexGeometry.Topology.Cohomology.Rational.IntegralCoordinates
import ComplexGeometry.Topology.Cohomology.Rational.RationalHomeomorph

/-!
# Finiteness of the cohomological action for a smooth family of curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module RationalCohomology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [PreconnectedSpace X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  (a : E ≃ₗ[ℂ] ℂ × ℂ)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  [SecondCountableTopology X] [SecondCountableTopology B] [Nontrivial B]
  {F : Type} [TopologicalSpace F]
  {u : ℂ → B} (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u)
  (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  (he : Continuous fun v : ℂ × F ↦ (e v.1 v.2).val)

include hp hpr a hd hc hu he in
/-- For a holomorphic submersion the translations preserving the base
map act through a finite group on rational first cohomology. -/
theorem finite_range_markingReturn :
    (Set.range fun w ↦ pullback (markingReturn e w).toContinuousMap 1).Finite := by
  let Y := ↥(p ⁻¹' {u 0})
  let A := regularFiberAtlas a hp (u 0) (fun y _ ↦ hd y)
  let := A.chartedSpace
  let := A.isManifold
  let : CompactSpace Y := isCompact_iff_compactSpace.mp
    (hpr.isCompact_preimage isCompact_singleton)
  let : ConnectedSpace Y := isConnected_iff_connectedSpace.mp (hc (u 0))
  have hfinite (n : ℕ) : Module.Finite ℤ (IntegralHomology F n) := by
    let := moduleFinite_integralHomology_compact ℂ Y n
    exact Module.Finite.of_surjective _ (Singular.bijective_map_homeomorph
      (e 0).symm n).surjective
  let := hfinite 1
  let := hfinite 2
  obtain ⟨q⟩ := nonempty_rationalCohomology_two_curve Y
  let Q := (homeomorphPullback (e 0).symm 2).trans q
  obtain ⟨I,hI,x,hx⟩ := exists_basis_integral_pullback F 1
  have heq := hasEquations_fiberPeriodRelations hp hpr a hd hc hu e he x
  have hconst := fiberPeriodRelations_eq hp hpr a hd hc hu e he x
  refine finite_period_pullbacks Q x heq 0 ?_ (markingReturn e)
    (fun w ↦ hx (markingReturn e w).toContinuousMap) ?_
  · intro z hz hne
    exact periodArea_ne_zero_of_homeomorph (e 0).symm Q x.linearIndependent hne hz
  · intro w z hz
    rw [hconst 0 w.val]
    exact mem_fiberPeriodRelations_changeMarking hp hpr a (u w.val) (fun y _ ↦ hd y)
      (e w.val) x (fun y _ ↦ hd y) (e 0) (mem_translationPeriods.mp w.property).eq hz

end ComplexGeometry
