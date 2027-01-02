module

public import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineBoundary
public import ComplexGeometry.Sheaf.Module.Local.ModuleFiber
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberLineKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic.TypeStar

/-!
# The injective map from the specialization of a higher direct image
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

/-- The base change homomorphism to cohomology on the whole Cartier fiber. -/
def fiberLineBaseChange (q : ℕ) :
    moduleFiber (R q) b →ₗ[ℂ] moduleCohomology (divisorModule s K) q :=
  (moduleFiberKernel (R q) b).liftQ (fiberLineRestriction hp b K q)
    (ker_fiberLineRestriction hp b K hd q).ge

theorem fiberLineBaseChange_apply (q : ℕ) (v : moduleStalk (R q) b) :
    fiberLineBaseChange hp b K hd q (moduleFiberMap _ b v) =
      fiberLineRestriction hp b K q v := rfl

theorem injective_fiberLineBaseChange (q : ℕ) :
    Injective (fiberLineBaseChange hp b K hd q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨w,rfl⟩ := (moduleFiberKernel (R q) b).mkQ_surjective v
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [← ker_fiberLineRestriction hp b K hd q]
  exact hv

theorem exact_fiberLineBaseChange_boundary (q : ℕ) :
    Function.Exact (fiberLineBaseChange hp b K hd q) (fiberLineBoundary hp b K hd q) := by
  intro v
  rw [exact_fiberLineRestriction_boundary hp b K hd q v]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨moduleFiberMap _ b u,hu⟩
  · rintro ⟨u,hu⟩
    obtain ⟨w,rfl⟩ := (moduleFiberKernel (R q) b).mkQ_surjective u
    exact ⟨w,hu⟩

end ComplexGeometry
