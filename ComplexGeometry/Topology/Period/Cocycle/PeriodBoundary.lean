module

public import ComplexGeometry.Topology.Period.Extension.LocalVanishing
public import ComplexGeometry.Topology.Connectedness.TraceConnected

/-!
# Local tests at the missing points
-/

public section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T] {U : Set X}

/-- For an open set the connected trace condition only needs checking
at points of its complement. -/
theorem hasConnectedTrace_of_complement [LocallyPathConnectedSpace U] (ho : IsOpen U)
    (h : ∀ x ∉ U, ∀ V ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      IsPathConnected ((Subtype.val : U → X) ⁻¹' W)) : HasConnectedTrace U := by
  intro x V hV
  by_cases hx : x ∈ U
  · let z : U := ⟨x, hx⟩
    obtain ⟨S, ⟨hs, hz, hc⟩, hS⟩ := (isOpen_isPathConnected_basis z).mem_iff.mp
      (continuous_subtypeVal.continuousAt.preimage_mem_nhds hV)
    refine ⟨Subtype.val '' S, ho.isOpenMap_subtypeVal _ hs, ⟨z, hz, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hS hy
    rwa [preimage_image_eq _ Subtype.val_injective]
  exact h x hx V hV

variable {p : T → U} {u : T → R} {L : FirstHomology U →+ R}

/-- Local vanishing on the interior follows from a single branch. -/
theorem IsCoverPeriod.locallyZero_of_complement {hp : IsCoveringMap p}
    (hl : IsCoverPeriod hp u L) (hs : Surjective p) (ho : IsOpen U)
    (hz : ∀ x ∉ U, ∃ V ∈ 𝓝 x, ∀ z : U, ∀ γ : Path z z, (∀ t, (γ t).val ∈ V) →
      L (hurewicz z (.of (.mk γ))).toAdd = 0) : LocallyZeroPeriod U L := by
  intro x
  by_cases hx : x ∈ U
  · obtain ⟨a, ha⟩ := hs ⟨x, hx⟩
    obtain ⟨e, he, he'⟩ := hp.isLocalHomeomorph a
    have hm : (⟨x, hx⟩ : U) ∈ e.target := by rw [← ha, he']; exact e.map_source he
    refine ⟨Subtype.val '' e.target,
      (ho.isOpenMap_subtypeVal _ e.open_target).mem_nhds ⟨_, hm, rfl⟩, fun z γ hγ ↦ ?_⟩
    have hmem (t) : γ t ∈ e.target := Subtype.val_injective.mem_set_image.mp (hγ t)
    let Γ : C(unitInterval, T) :=
      ⟨e.symm ∘ γ, e.continuousOn_symm.comp_continuous γ.continuous hmem⟩
    have hΓ : p ∘ Γ = γ := by
      rw [he']
      exact funext fun t ↦ e.right_inv (hmem t)
    rw [hl.evaluate γ Γ hΓ]
    change u (e.symm (γ 1)) - u (e.symm (γ 0)) = 0
    rw [γ.target, γ.source, sub_self]
  exact hz x hx

end ComplexGeometry
