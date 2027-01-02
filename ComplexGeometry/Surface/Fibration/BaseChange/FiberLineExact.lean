module

public import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineSpecialization
import ComplexGeometry.Algebra.LinearMap.ExactKernelChange
public import ComplexGeometry.Sheaf.Module.Curve.StalkParameter
import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineParameter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The exact sequence for base change at one Cartier fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Module LineCocycle holomorphicGerms
open scoped moduleStalk

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hd : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})

local notation "s" => fiberDivisorSection hp b
local notation "R" => higherDirectImage hp K.moduleSheaf

/-- After choosing an equation of the fiber, the last term is the kernel
of multiplication by the parameter in the next higher direct image. -/
theorem exists_exact_fiberLineBaseChange (q : ℕ) :
    ∃ δ : moduleCohomology (divisorModule s K) q →ₗ[ℂ] moduleParameterKernel (R (q+1)) b,
      Function.Exact (fiberLineBaseChange hp b K hd q) δ ∧ Surjective δ := by
  obtain ⟨σ,hσ⟩ := exists_fiberLineStalkEquiv hp b K (q+1)
  exact exists_surjective_exact_to_ker (exact_fiberLineBaseChange_boundary hp b K hd q)
    (exact_fiberLineBoundary hp b K hd q) σ hσ

end ComplexGeometry
