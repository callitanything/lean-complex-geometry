module

public import ComplexGeometry.Fibration.Plane.PunctureCover
public import ComplexGeometry.Fibration.Plane.PuncturedPlane
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Topology.Plane.PlaneCover
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Topology.Sheaves.Init
public import ComplexGeometry.Divisor.Meridian.PrincipalMeridians
public import ComplexGeometry.Fibration.Plane.PunctureChart
public import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
public import ComplexGeometry.Topology.Plane.AxisSlitCover
public import ComplexGeometry.Topology.Plane.FiniteAxis

/-!
# The open complement of one point of a topological plane
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type} [TopologicalSpace B] (e : B ≃ₜ ℂ) (b : B)
  {V : Opens B} (hv : ∀ y, y ∈ V ↔ y ≠ b)

include hv e

private noncomputable def onePunctureHomeomorph : V ≃ₜ ({e b}ᶜ : Set ℂ) :=
  e.subtype (fun y ↦ by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, e.injective.ne_iff] using hv y)

theorem firstBettiNumber_one_puncture : firstBettiNumber V = 1 := by
  rw [firstBettiNumber_eq_of_homeomorph _ ⟨onePunctureHomeomorph e b hv⟩,
    firstBettiNumber_punctured_plane (Set.finite_singleton _)]
  simp

theorem nonempty_planeCover_one_puncture (a : V) : Nonempty (PlaneCover a) := by
  let ee := onePunctureHomeomorph e b hv
  exact PlaneCover.nonempty_of_homeomorph ee a
    (nonempty_planeCover_complex (Set.finite_singleton _) (ee a))

end ComplexGeometry
