module

public import ComplexGeometry.Topology.Map.Components.FibreComponentSpace
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.DiscreteSubset

/-!
# Recognising a map whose fibres are the components of the original fibres
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

open Topology TopologicalSpace

namespace FibreComponentSpace

variable {X B : Type*} [TopologicalSpace X] {p : X → B} {U : Opens X}
  (hs : project p ⁻¹' (project p '' (U : Set X)) = (U : Set X))

include hs

theorem isPreconnected_restricted_project (x : U) :
    IsPreconnected {y : U | project p y.val = project p x.val} := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have he : (Subtype.val : U → X) '' {y : U | project p y.val = project p x.val} =
      project p ⁻¹' {project p x.val} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hy
      have hyU : y ∈ (U : Set X) := by
        rw [← hs]
        exact ⟨x.val,x.property,(show project p y = project p x.val from hy).symm⟩
      exact ⟨⟨y,hyU⟩,hy,rfl⟩
  erw [he]
  exact (isConnected_fibre_project p _).isPreconnected

/-- On a saturated open, a continuous map with preconnected fibres
refining those of the projection and taking only finitely many values
on each original fibre separates precisely its components. -/
theorem project_eq_iff_of_finite_image {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {g : U → Y} (hg : Continuous g) (hc : ∀ w, IsPreconnected (g ⁻¹' {w}))
    (he : ∀ x y : U, g x = g y → p x.val = p y.val)
    (hf : ∀ x : U, (g '' {y : U | p y.val = p x.val}).Finite) (x y : U) :
    project p x.val = project p y.val ↔ g x = g y := by
  constructor
  · intro hxy
    have hi := (isPreconnected_restricted_project hs y).image g hg.continuousOn
    have hfin : (g '' {z : U | project p z.val = project p y.val}).Finite :=
      (hf y).subset (image_mono fun z hz ↦ congrArg (base p) hz)
    exact hi.isDiscrete_iff_subsingleton.mp hfin.isDiscrete ⟨x,hxy,rfl⟩ ⟨y,rfl,rfl⟩
  · intro hxy
    have hv := (hc (g y)).image (Subtype.val : U → X) continuous_subtypeVal.continuousOn
    apply (project_eq_iff p).mpr
    apply hv.subset_connectedComponentIn ⟨y,rfl,rfl⟩ _ ⟨x,hxy,rfl⟩
    rintro _ ⟨z,hz,rfl⟩
    exact he z y hz

end FibreComponentSpace

end ComplexGeometry
