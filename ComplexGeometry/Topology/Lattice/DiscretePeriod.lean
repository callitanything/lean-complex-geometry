module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Lifting a continuous difference with discrete image to locally constant periods
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X : Type*} [TopologicalSpace X] {P : Type*} [AddCommGroup P]
  {L : Submodule ℤ ℂ} [DiscreteTopology L]

theorem exists_locallyConstant_period (k : P →+ ℂ)
    (hk : ∀ z ∈ L, ∃ a, k a = z) {f : X → ℂ}
    (hf : Continuous f) (hl : ∀ x, f x ∈ L) :
    ∃ g : X → P, IsLocallyConstant g ∧ ∀ x, k (g x) = f x := by
  choose s hs using fun z : L ↦ hk z z.property
  let fL : X → L := fun x ↦ ⟨f x, hl x⟩
  have hc : Continuous fL := hf.subtype_mk hl
  have hloc : IsLocallyConstant fL := (IsLocallyConstant.iff_continuous fL).2 hc
  refine ⟨s ∘ fL, hloc.comp s, ?_⟩
  intro x
  exact hs (fL x)

end ComplexGeometry
