module

import ComplexGeometry.Surface.Fibration.Divisor.PartialFiberConstants
public import ComplexGeometry.Curve.Divisor.Section.DivisorUnit
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Divisor.Structure.ThickeningConstants
import ComplexGeometry.Fibration.Connected.GeneralFibers
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma

/-!
# Global functions on a possibly nonreduced fiber of a surface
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
  [PreconnectedSpace X] (d : Module.finrank ℂ E = 2)

include hpr hc d in
theorem finrank_divisorStructure_fiber :
    Module.finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 0) =
      1 := by
  let : Nonempty B := ⟨b⟩
  let : Infinite B := infinite_curve B
  obtain ⟨c,hcb⟩ := exists_ne b
  obtain ⟨x,hx⟩ := (hc c).nonempty
  have D := compact_fiberDivisorSection hp b hpr ⟨x,(show p x = c from hx).trans_ne hcb⟩
  let := D.finite.fintype
  exact D.finrank_full_fiber hp b hpr hc d

include hpr hc d in
theorem existsUnique_constant_fiber
    (v : moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 0) :
    ∃! c : ℂ, c • divisorOne (fiberDivisorSection hp b) = v :=
  existsUnique_constant_of_finrank_one _
    (IsCompactDivisor.connected_fiber_support hp b (hc b)).nonempty
    (finrank_divisorStructure_fiber hp b hpr hc d) v

include hpr d in
theorem finrank_divisorStructure_fiber_of_codiscrete
    (h : ∀ᶠ c in Filter.codiscrete B, IsConnected (p ⁻¹' {c})) :
    Module.finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 0) =
      1 := by
  let : Nonempty B := ⟨b⟩
  exact finrank_divisorStructure_fiber hp b hpr
    (isOpenMap_and_connected_fibers hp hpr h).2.2 d

end ComplexGeometry
