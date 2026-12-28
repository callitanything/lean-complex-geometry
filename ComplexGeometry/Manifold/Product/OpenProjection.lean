module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Computing projections on open submanifolds in the ambient coordinates
-/

public section

open Function Set
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {𝕜 E F Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace Y] [ChartedSpace E Y]

theorem exists_open_projection {U : TopologicalSpace.Opens F} [Nonempty U] {p : U → Y}
    (hp : IsLocalDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, E) ∞ p) (j : E ≃L[𝕜] F) :
    ∃ π : E → Y, IsLocalDiffeomorphOn 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ π (j ⁻¹' (U : Set F)) ∧
      ∀ x : U, π (j.symm x.val) = p x := by
  let i : U → F := Subtype.val
  let e := invFun i
  have hl : LeftInverse e i := leftInverse_invFun Subtype.val_injective
  have hr (x : F) (hx : x ∈ U) : i (e x) = x := invFun_eq ⟨⟨x, hx⟩, rfl⟩
  let d : PartialDiffeomorph 𝓘(𝕜, F) 𝓘(𝕜, F) F U ∞ :=
    { toPartialEquiv :=
        { toFun := e
          invFun := i
          source := U
          target := univ
          map_source' := fun _ _ ↦ trivial
          map_target' := fun x _ ↦ x.property
          left_inv' := hr
          right_inv' := fun x _ ↦ hl x }
      open_source := U.isOpen
      open_target := isOpen_univ
      contMDiffOn_toFun := by
        intro x hx
        apply ContMDiffAt.contMDiffWithinAt
        apply (ContMDiffAt.subtypeVal_comp_iff U e x).mp
        apply contMDiffAt_id.congr_of_eventuallyEq
        filter_upwards [U.isOpen.mem_nhds hx] with y hy
        exact hr y hy
      contMDiffOn_invFun := contMDiff_subtypeVal.contMDiffOn }
  refine ⟨p ∘ e ∘ j, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (j.toDiffeomorph.isLocalDiffeomorph x.val).comp _ _
      ((d.isLocalDiffeomorphAt _ _ _ x.property).comp _ _ (hp _))
  · simp only [comp_apply, j.apply_symm_apply]
    exact congrArg p (hl x)

end ComplexGeometry
