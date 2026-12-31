module

public import ComplexGeometry.Fibration.Connected.CodiscreteFibers

/-!
# Density in an open set with at most one missing point
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] {U V : Opens B}

theorem dense_inter_of_punctured (b : U) (i : ∀ y ∈ U, y ≠ b.val → y ∈ V) :
    Dense {a : U | a.val ∈ U ⊓ V} := by
  let : T1Space U := ChartedSpace.t1Space ℂ U
  have hc : ({b} : Set U)ᶜ ∈ Filter.codiscrete U :=
    compl_mem_codiscrete_iff.mpr ⟨(Set.finite_singleton b).isClosed,
      (Set.finite_singleton b).isDiscrete⟩
  apply (dense_of_mem_codiscrete_curve hc).mono
  intro a ha
  have hab : a ≠ b := by simpa using ha
  have hab' : a.val ≠ b.val := fun he ↦ hab (Subtype.ext he)
  exact ⟨a.property, i a.val a.property hab'⟩

end ComplexGeometry
