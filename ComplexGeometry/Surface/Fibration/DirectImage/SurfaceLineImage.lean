module

public import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineVanishing
import ComplexGeometry.Surface.Divisor.Cohomology.CompactDivisorCohomology
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberSecondImage
import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineKernel

/-!
# Specialization in positive degree for a line bundle on a surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits LineCocycle

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

local notation "s" => fiberDivisorSection hp b

variable (hd : Dense {x | (fiberDivisorSection hp b).val x ≠ 0}) [T2Space X] (hpr : IsProperMap p)
  (d : Module.finrank ℂ E = 2)

include hd hpr d

omit [T2Space B] in
theorem subsingleton_surfaceFiberLine (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (moduleCohomology (divisorModule s K) q) := by
  have hD : IsCompactDivisor s :=
    ⟨hd,by rw [fiberDivisor_support]; exact hpr.isCompact_preimage isCompact_singleton⟩
  exact hD.subsingleton_cohomology d K q hq

theorem subsingleton_lineImageStalk_surface (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (moduleStalk (higherDirectImage hp K.moduleSheaf q) b) :=
  subsingleton_imageStalk_of_subsingleton_fiberLine hp b K hd hpr q
    (subsingleton_surfaceFiberLine hp b K hd hpr d q hq)

omit hd in
theorem isZero_higherDirectImage_line_surface
    (h : ∀ y, Dense {x | (fiberDivisorSection hp y).val x ≠ 0}) (q : ℕ) (hq : 2 ≤ q) :
    IsZero (higherDirectImage hp K.moduleSheaf q) :=
  isZero_of_subsingleton_moduleStalk fun y ↦
    subsingleton_lineImageStalk_surface hp y K (h y) hpr d q hq

/-- Positive degree base change for a proper surface map at a Cartier fiber.
No conditions on connectedness, smoothness or reducedness of the fiber are required. -/
def surfaceLineBaseChange (hd : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
    (hpr : IsProperMap p)
  (d : Module.finrank ℂ E = 2) (q : ℕ) (hq : 0 < q) :
    moduleFiber (higherDirectImage hp K.moduleSheaf q) b ≃ₗ[ℂ]
      moduleCohomology (divisorModule s K) q :=
  fiberLineBaseChangeOfVanishing hp b K hd hpr q
    (subsingleton_surfaceFiberLine hp b K hd hpr d (q+1) (by omega))

theorem surfaceLineBaseChange_apply (q : ℕ) (hq : 0 < q)
    (v : moduleStalk (higherDirectImage hp K.moduleSheaf q) b) :
    surfaceLineBaseChange hp b K hd hpr d q hq (moduleFiberMap _ b v) =
      fiberLineRestriction hp b K q v := rfl

theorem subsingleton_lineImageStalk_surface_iff (q : ℕ) (hq : 0 < q) :
    Subsingleton (moduleStalk (higherDirectImage hp K.moduleSheaf q) b) ↔
      Subsingleton (moduleCohomology (divisorModule s K) q) := by
  refine ⟨fun hz ↦ ?_,subsingleton_imageStalk_of_subsingleton_fiberLine hp b K hd hpr q⟩
  exact (surjective_fiberLineRestriction_of_subsingleton_succ hp b K hd hpr q
    (subsingleton_surfaceFiberLine hp b K hd hpr d (q+1) (by omega))).subsingleton

end ComplexGeometry
