module

public import ComplexGeometry.Manifold.OneForm.Period.LocalLift

/-!
# Local representatives for maps to a translation quotient
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LatticePrimitives

open Module

variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} [DiscreteTopology L]
  {Y : Type} [TopologicalSpace Y] {r : Y → AddAction.orbitRel.Quotient L (J → ℂ)}

/-- Representatives depend only on the image point. This allows the
domains for a period map to be saturated over its target. -/
theorem exists_quotient_lift (hr : Continuous r) (y : Y) :
    ∃ (V : Opens Y) (v : Y → J → ℂ), y ∈ V ∧
      (∀ z ∈ V, ContinuousAt v z) ∧ (∀ z ∈ V, translationProjection L (v z) = r z) ∧
      ∀ z w, r z = r w → (z ∈ V ↔ w ∈ V) ∧ v z = v w := by
  obtain ⟨u,hu⟩ : ∃ u, translationProjection L u = r y := Quotient.mk_surjective _
  obtain ⟨a,ha,he⟩ := (isCoveringMap_translationProjection L).isLocalHomeomorph u
  let V : Opens Y := ⟨r ⁻¹' a.target,a.open_target.preimage hr⟩
  refine ⟨V,a.symm ∘ r,?_,fun z hz ↦ (a.symm.continuousAt hz).comp hr.continuousAt,?_,?_⟩
  · change r y ∈ a.target
    rw [← hu,he]
    exact a.map_source ha
  · intro z hz
    rw [he]
    exact a.right_inv hz
  · intro z w h
    exact ⟨show r z ∈ a.target ↔ r w ∈ a.target by rw [h],congrArg a.symm h⟩

end ComplexGeometry.LatticePrimitives
