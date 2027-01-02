module

import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import ComplexGeometry.Surface.Elliptic.Fibers
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
import ComplexGeometry.Fibration.RegularFiber.RegularFiberDivisor
import ComplexGeometry.Divisor.Hypersurface.Cohomology
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Comparison with the genus of a single regular fiber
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
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

variable (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

theorem finrank_divisorStructure_regular :
    finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1) =
      (regularFiberAtlas e hp b hd).genus := by
  let a := regularFiberAtlas e hp b hd
  let := a.chartedSpace
  let := a.isManifold
  have he := (isClosed_singleton.preimage hp.continuous (t := {b})).isClosedEmbedding_subtypeVal
  have hs : IsDefiningSection (fiberDivisorSection hp b)
      (range (Subtype.val : ↥(p ⁻¹' {b}) → X)) := by
    rw [Subtype.range_val]
    exact isDefiningSection_fiberDivisorSection hp b hd
  exact (hs.divisorCohomologyEquiv (LineCocycle.trivial E X) a.contMDiff_val he
    a.injective_mfderiv_val 1).finrank_eq

variable [CompactSpace X] [PreconnectedSpace X] [CompactSpace B] [ConnectedSpace B]
  (d : finrank ℂ E = 2)

include hc d in
theorem finrank_divisorStructure_fiber_one_eq (c : B) :
    finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1) =
    finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp c)) 1) := by
  have hproper := hp.continuous.isProperMap
  have D := fun z ↦ isCompactDivisor_of_connected_fibers hp z hproper hc
  have he := (D b).fiber_arithmeticGenus_eq hp b d c (D c)
  rw [arithmeticGenus_eq_finrank_fiber hp b hproper hc d,
    arithmeticGenus_eq_finrank_fiber hp c hproper hc d] at he
  exact_mod_cast he

include hc in
theorem finrank_divisorStructure_fiber_eq_genus (c : B) :
    finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp c)) 1) =
      (regularFiberAtlas e hp b hd).genus := by
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  rw [finrank_divisorStructure_fiber_one_eq hp c hc d b]
  exact finrank_divisorStructure_regular hp b e hd

end ComplexGeometry
