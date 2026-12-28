module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Ambient representatives of holomorphic functions on open domains
-/

public section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

theorem exists_open_scalar {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {U : TopologicalSpace.Opens E} [Nonempty U] {u : U → F}
    (hu : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) ∞ u) :
    ∃ f : E → F, (∀ x : U, DifferentiableAt 𝕜 f x.val) ∧ ∀ x : U, f x.val = u x := by
  let i : U → E := Subtype.val
  let e := invFun i
  have hl : LeftInverse e i := leftInverse_invFun Subtype.val_injective
  refine ⟨u ∘ e, fun x ↦ ?_, fun x ↦ congrArg u (hl x)⟩
  have hd : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ e x.val := by
    apply (ContMDiffAt.subtypeVal_comp_iff U e x.val).mp
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    exact invFun_eq ⟨⟨y, hy⟩, rfl⟩
  exact ((hu.contMDiffAt.comp _ hd).mdifferentiableAt (by simp)).differentiableAt

end ComplexGeometry
