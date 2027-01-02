module

import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageRank
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.LineBundle.Sheaf.FrameCoverIso
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.LineBundle.Sheaf.FrameCover
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Local.ModuleFiber
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Sheaf.Module.Coordinates.TupleFiberRank
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageLocallyFree
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageSpecialization
import ComplexGeometry.Surface.Fibration.Divisor.FiberGenus

/-!
# The first image line of a genus one fibration
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace X] (hpr : IsProperMap p)
  [PreconnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c}))

open Module LineCocycle HolomorphicModule

include hpr hc

theorem finrank_divisorStructure_of_one_regularFiber (b : B) :
    finrank ℂ (moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1) =
      (regularFiberAtlas e hp c hd).genus := by
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have ha (y : B) := (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc y).isConnected
  exact (finrank_divisorStructure_fiber_eq_of_proper hp b hpr ha d c).trans
    (finrank_divisorStructure_regular hp c e hd)

theorem firstImageRank_of_one_regularFiber (b : B) :
    finrank ℂ (moduleFiber (holomorphicFirstDirectImage hp) b) =
      (regularFiberAtlas e hp c hd).genus := by
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have ha (y : B) := (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc y).isConnected
  exact (firstImageBaseChange hp b hpr ha d).finrank_eq.trans
    (finrank_divisorStructure_of_one_regularFiber hp hpr e c hd hc b)

theorem nonempty_firstImage_frameCover (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    Nonempty (FrameCover (holomorphicFirstDirectImage hp) B) := by
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have ha (y : B) := (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc y).isConnected
  exact nonempty_frameCover_of_finrank_moduleFiber
    (exists_freeTuple_holomorphicFirstDirectImage hp hpr ha d) c
    ((firstImageRank_of_one_regularFiber hp hpr e c hd hc c).trans hg)

/-- One connected regular fiber of genus one suffices to realize the
first higher direct image of the structure sheaf by a holomorphic line. -/
theorem exists_firstImageLine_of_genus_one (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    ∃ R : LineCocycle ℂ B B, Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) := by
  obtain ⟨C⟩ := nonempty_firstImage_frameCover hp hpr e c hd hc hg
  exact ⟨C.line,⟨C.moduleIso⟩⟩

end ComplexGeometry
