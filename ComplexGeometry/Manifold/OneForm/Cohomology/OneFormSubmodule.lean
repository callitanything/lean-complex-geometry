module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import ComplexGeometry.Manifold.OneForm.Cohomology.ClosedOneForm
import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormPoincare

/-!
# The first real de Rham cohomology group

The quotient uses smooth closed forms and differentials of globally
defined smooth real functions, with no countability assumptions.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealOneForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {α η : RealOneForm E M}
  {u v : M → ℝ}

theorem exact_zero : (0 : RealOneForm E M).Exact :=
  ⟨fun _ ↦ 0,contMDiff_const,funext fun _ ↦ mvfderiv_const _⟩

theorem Exact.add (h : α.Exact) (k : η.Exact) : (α + η).Exact := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨u + v,hu.add hv,funext fun x ↦ mvfderiv_add
    ((hu x).mdifferentiableAt (by simp)) ((hv x).mdifferentiableAt (by simp))⟩

theorem Exact.smul (h : α.Exact) (r : ℝ) : (r • α).Exact := by
  obtain ⟨u,hu,rfl⟩ := h
  have hc : ContDiff ℝ ∞ (fun y : ℝ ↦ r * y) := contDiff_const.mul contDiff_id
  refine ⟨r • u,hc.contMDiff.comp hu,?_⟩
  funext x
  rw [mvfderiv_const_smul]
  rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem Closed.add (h : α.Closed) (k : η.Closed) : (α + η).Closed := by
  apply LocallyExact.closed
  intro x
  obtain ⟨u,hu⟩ := h.locallyExact x
  obtain ⟨v,hv⟩ := k.locallyExact x
  exact ⟨_,hu.add hv⟩

theorem Closed.smul (h : α.Closed) (r : ℝ) : (r • α).Closed := by
  apply LocallyExact.closed
  intro x
  obtain ⟨u,hu⟩ := h.locallyExact x
  exact ⟨_,hu.smul r⟩

end RealOneForm

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

def closedOneForms : Submodule ℝ (RealOneForm E M) where
  carrier := {α | α.Closed}
  zero_mem' := RealOneForm.exact_zero.locallyExact.closed
  add_mem' := fun h k ↦ RealOneForm.Closed.add h k
  smul_mem' := fun r _ h ↦ RealOneForm.Closed.smul h r

def exactOneForms : Submodule ℝ (closedOneForms E M) where
  carrier := {α | α.val.Exact}
  zero_mem' := RealOneForm.exact_zero
  add_mem' := fun h k ↦ RealOneForm.Exact.add h k
  smul_mem' := fun r _ h ↦ RealOneForm.Exact.smul h r

/-- Fix the ambient additive group before instantiating the quotient on
a submodule of a dependent function space. -/
abbrev RealOneForm.quotient (V : Type*) [AddCommGroup V] [Module ℝ V] (S : Submodule ℝ V) := V ⧸ S

abbrev FirstDeRham := RealOneForm.quotient ↥(closedOneForms E M) (exactOneForms E M)

variable {E M}

theorem mem_closedOneForms {α : RealOneForm E M} : α ∈ closedOneForms E M ↔ α.Closed := Iff.rfl

theorem mem_exactOneForms {α : closedOneForms E M} : α ∈ exactOneForms E M ↔ α.val.Exact := Iff.rfl

theorem firstDeRham_mk_eq_zero {α : closedOneForms E M} :
    (Submodule.Quotient.mk α : FirstDeRham E M) = 0 ↔ α.val.Exact :=
  (Submodule.Quotient.mk_eq_zero _).trans mem_exactOneForms

end ComplexGeometry
