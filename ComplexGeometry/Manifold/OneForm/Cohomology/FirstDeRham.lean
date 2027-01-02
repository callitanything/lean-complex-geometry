module

public import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormSubmodule
public import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormRealization
public import ComplexGeometry.Topology.Betti.VerticalCharacter
public import Mathlib.LinearAlgebra.Isomorphisms
public import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormPeriod
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormCocycle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.TypeStar

/-!
# The real de Rham isomorphism in degree one

The comparison is by periods on the project's integral singular
homology. It does not require finite generation of that homology.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [PathConnectedSpace M]

def oneFormPeriod : closedOneForms E M →ₗ[ℝ] (FirstHomology M →+ ℝ) := by
  have h (α : closedOneForms E M) := (mem_closedOneForms.mp α.property).existsUnique_period.exists
  exact
    { toFun := fun α ↦ (h α).choose
      map_add' := fun α η ↦ (h (α + η)).choose_spec.unique
        ((h α).choose_spec.add (h η).choose_spec)
      map_smul' := fun r α ↦ (h (r • α)).choose_spec.unique ((h α).choose_spec.smul r) }

theorem isPeriod_oneFormPeriod (α : closedOneForms E M) :
    α.val.IsPeriod (oneFormPeriod E M α) :=
  (mem_closedOneForms.mp α.property).existsUnique_period.exists.choose_spec

theorem ker_oneFormPeriod : LinearMap.ker (oneFormPeriod E M) = exactOneForms E M := by
  ext α
  rw [LinearMap.mem_ker,mem_exactOneForms,RealOneForm.exact_iff_isPeriod_zero]
  have h := isPeriod_oneFormPeriod E M α
  exact ⟨fun he ↦ he ▸ h,h.unique⟩

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

theorem surjective_oneFormPeriod : Surjective (oneFormPeriod E M) := by
  intro L
  obtain ⟨α,hα,hL⟩ := exists_closed_form_of_character E L
  exact ⟨⟨α,hα⟩,(isPeriod_oneFormPeriod E M ⟨α,hα⟩).unique hL⟩

def firstDeRhamEquiv : FirstDeRham E M ≃ₗ[ℝ] (FirstHomology M →+ ℝ) :=
  (Submodule.quotEquivOfEq (M := ↥(closedOneForms E M)) _ _ (ker_oneFormPeriod E M).symm).trans
    ((oneFormPeriod E M).quotKerEquivOfSurjective (surjective_oneFormPeriod E M))

theorem firstDeRhamEquiv_mk (α : closedOneForms E M) :
    firstDeRhamEquiv E M (Submodule.Quotient.mk α) = oneFormPeriod E M α := rfl

theorem isPeriod_firstDeRhamEquiv (α : closedOneForms E M) :
    α.val.IsPeriod (firstDeRhamEquiv E M (Submodule.Quotient.mk α)) :=
  isPeriod_oneFormPeriod E M α

theorem firstBettiNumber_eq_rank_firstDeRham :
    firstBettiNumber M = Cardinal.toENat (Module.rank ℝ (FirstDeRham E M)) := by
  rw [firstBettiNumber_eq_rank_homology_characters]
  simpa only [Cardinal.toENat_lift] using
    congrArg Cardinal.toENat (firstDeRhamEquiv E M).lift_rank_eq.symm

end ComplexGeometry
