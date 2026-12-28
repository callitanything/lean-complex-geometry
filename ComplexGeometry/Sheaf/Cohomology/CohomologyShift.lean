module

public import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
public import Mathlib.Algebra.Exact.Basic

/-!
# Connecting maps through an acyclic middle term
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}

variable (hS : S.ShortExact)
  (h₂ : ∀ n, Subsingleton (moduleCohomology S.X₂ (n+1)))

include h₂

theorem surjective_moduleCohomologyδ (n : ℕ) :
    Function.Surjective (moduleCohomologyδ hS n) := by
  have := h₂ n
  exact (LinearMap.surjective_iff_eq_zero_of_exact (moduleCohomologyδ_exact hS n)).mpr
    (Subsingleton.elim _ _)

theorem bijective_moduleCohomologyδ (n : ℕ) :
    Function.Bijective (moduleCohomologyδ hS (n+1)) := by
  have := h₂ n
  refine ⟨?_,surjective_moduleCohomologyδ hS h₂ _⟩
  apply (LinearMap.injective_iff_eq_zero_of_exact (moduleCohomologyMap_exact_δ hS (n+1))).mpr
  exact Subsingleton.elim _ _

def moduleCohomologyShift (n : ℕ) :
    moduleCohomology S.X₃ (n+1) ≃ₗ[ℂ] moduleCohomology S.X₁ (n+1+1) :=
  LinearEquiv.ofBijective _ (bijective_moduleCohomologyδ hS h₂ n)

end ComplexGeometry
