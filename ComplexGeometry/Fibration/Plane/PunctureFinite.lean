module

public import ComplexGeometry.Fibration.Plane.PuncturedPlane
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Topology.Sheaves.Init
public import ComplexGeometry.Divisor.Meridian.PrincipalMeridians
public import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure

/-!
# Finite generation for a punctured topological disc
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type} [TopologicalSpace B] (e : B ≃ₜ ℂ) (b : B)
  {V : Opens B} (hv : ∀ y, y ∈ V ↔ y ≠ b)

include e hv in
theorem moduleFinite_firstHomology_one_puncture :
    Module.Finite ℤ (FirstHomology ↥V) := by
  classical
  let k : V ≃ₜ ({e b}ᶜ : Set ℂ) :=
    e.subtype (fun y ↦ by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, e.injective.ne_iff] using hv y)
  let : Fintype ({e b} : Set ℂ) := (Set.finite_singleton _).fintype
  obtain ⟨basis⟩ := nonempty_basis_punctured_plane (Set.finite_singleton (e b))
  let c := basis.map (FirstHomology.homeomorphEquiv k.symm).toIntLinearEquiv
  exact Module.Finite.equiv c.equivFun.symm

end ComplexGeometry
