module

import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageLocallyFree
import ComplexGeometry.Sheaf.Module.Coordinates.TupleFiberRank
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Local.ModuleFiber
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Sheaf.Module.Tuple.TupleFiberBasis
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageSpecialization

/-!
# Constant dimension on complete fibers without compactness of the base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (d : Module.finrank ℂ E = 2)

open HolomorphicModule Module LineCocycle

include hpr hc d

theorem isLocallyConstant_firstImageRank :
    IsLocallyConstant (fun b ↦ finrank ℂ (moduleFiber (holomorphicFirstDirectImage hp) b)) :=
  isLocallyConstant_finrank_moduleFiber (exists_freeTuple_holomorphicFirstDirectImage hp hpr hc d)

/-- The cohomology of the structure sheaf of the full Cartier fiber
has constant dimension, even over a noncompact base. -/
theorem finrank_divisorStructure_fiber_eq_of_proper (c : B) :
    finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1) =
      finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp c)) 1) := by
  have hs : Surjective p := fun y ↦ (hc y).nonempty
  let := hs.denseRange.preconnectedSpace hp.continuous
  rw [← (firstImageBaseChange hp b hpr hc d).finrank_eq,
    ← (firstImageBaseChange hp c hpr hc d).finrank_eq]
  exact (isLocallyConstant_firstImageRank hp hpr hc d).apply_eq_of_preconnectedSpace b c

theorem card_firstImage_freeTuple {I : Type} [Fintype I] {D : Opens B} (hb : b ∈ D)
    {s : I → onOpen (holomorphicFirstDirectImage hp) D} (h : IsFreeTuple s) :
    Fintype.card I =
      finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1) :=
  (h.finrank_moduleFiber hb).symm.trans (firstImageBaseChange hp b hpr hc d).finrank_eq

end ComplexGeometry
