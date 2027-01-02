module

public import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic.Positivity.Finset
public import ComplexGeometry.Fibration.RegularValue.CodiscreteRegular

/-!
# Working on punctured neighborhoods in an open subset
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] {U : Opens B}

/-- Transfer a punctured-neighborhood calculation to the ambient base,
keeping a witness in the open set. -/
theorem eventually_nhdsNE_open_val {b : U} {P : U → Prop} (h : ∀ᶠ u in 𝓝[≠] b, P u) :
    ∀ᶠ y in 𝓝[≠] b.val, ∃ u : U, u.val = y ∧ P u := by
  have he : (Subtype.val : U → B) ⁻¹' {b.val} = {b} := by
    ext u
    exact Subtype.ext_iff.symm
  rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhdsWithin_preimage_eq {b.val}ᶜ b,
    preimage_compl]
  erw [he, eventually_map]
  exact h.mono fun u hu ↦ ⟨u,rfl,hu⟩

end ComplexGeometry
