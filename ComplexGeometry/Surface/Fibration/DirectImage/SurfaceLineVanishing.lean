module

import ComplexGeometry.Surface.Fibration.DirectImage.SurfaceLineImage
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Sheaf.DirectImage.Vanishing.VanishingOpen
import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberSecondImage
import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Openness of vanishing on the full fibers of a surface map
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits LineCocycle

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (K : LineCocycle E X ι)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  (hc : ∀ b, Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
  (hpr : IsProperMap p) (d : Module.finrank ℂ E = 2)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] in
theorem subsingleton_moduleStalk_of_isZero {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    (h : IsZero A) (x : X) : Subsingleton (moduleStalk A x) := by
  have hz (v : moduleStalk A x) : v = 0 := by
    obtain ⟨w,rfl⟩ := surjective_moduleStalkMap x (𝟙 A) v
    rw [h.eq_of_src (𝟙 A) 0, moduleStalkMap_zero_map]
  exact ⟨fun u v ↦ (hz u).trans (hz v).symm⟩

include hc hpr d

theorem isOpen_subsingleton_surfaceFiberLine (q : ℕ) (hq : 0 < q) :
    IsOpen {b | Subsingleton (moduleCohomology (divisorModule (fiberDivisorSection hp b) K) q)} := by
  simp_rw [← fun b ↦ subsingleton_lineImageStalk_surface_iff hp b K (hc b) hpr d q hq]
  exact isOpen_subsingleton_moduleStalk (K.isCoherent.higherDirectImage hp hpr q).isFiniteType

theorem isZero_lineImage_surface_iff (q : ℕ) (hq : 0 < q) :
    IsZero (higherDirectImage hp K.moduleSheaf q) ↔
      ∀ b, Subsingleton (moduleCohomology (divisorModule (fiberDivisorSection hp b) K) q) := by
  simp_rw [← fun b ↦ subsingleton_lineImageStalk_surface_iff hp b K (hc b) hpr d q hq]
  exact ⟨subsingleton_moduleStalk_of_isZero, isZero_of_subsingleton_moduleStalk⟩

end ComplexGeometry
