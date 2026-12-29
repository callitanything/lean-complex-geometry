module

public import ComplexGeometry.Surface.Fibration.BaseChange.FibreLineSpecialization
public import ComplexGeometry.Algebra.LinearMap.ExactKernelChange

/-!
# The exact sequence for base change at one Cartier fibre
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
  (hd : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})

local notation "s" => fibreDivisorSection hp b
local notation "R" => higherDirectImage hp K.moduleSheaf

/-- After choosing an equation of the fibre, the last term is the kernel
of multiplication by the parameter in the next higher direct image. -/
theorem exists_exact_fibreLineBaseChange (q : ℕ) :
    ∃ δ : moduleCohomology (divisorModule s K) q →ₗ[ℂ] moduleParameterKernel (R (q+1)) b,
      Function.Exact (fibreLineBaseChange hp b K hd q) δ ∧ Surjective δ := by
  obtain ⟨σ,hσ⟩ := exists_fibreLineStalkEquiv hp b K (q+1)
  exact exists_surjective_exact_to_ker (exact_fibreLineBaseChange_boundary hp b K hd q)
    (exact_fibreLineBoundary hp b K hd q) σ hσ

end ComplexGeometry
