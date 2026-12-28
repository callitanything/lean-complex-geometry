module

public import ComplexGeometry.Topology.Connectedness.ConnectedTrace

/-!
# Path connectivity of the dense subset
-/

public section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry.HasConnectedTrace

variable {X : Type*} [TopologicalSpace X] {U : Set X} (h : HasConnectedTrace U)

include h

theorem pathConnected [ConnectedSpace X] : PathConnectedSpace U := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨a, _⟩ := (h.neBot x).nonempty_of_mem univ_mem
  refine ⟨⟨a⟩, fun y z ↦ ?_⟩
  let f : U → Prop := fun t ↦ Joined y t
  have hs (i : X) : ∃! c : Prop, ∀ᶠ t in comap (Subtype.val : U → X) (𝓝 i), f t = c := by
    obtain ⟨V, ho, hi, _, hc⟩ := h i univ univ_mem
    obtain ⟨b, hb⟩ := hc.nonempty
    have he : ∀ᶠ t in comap (Subtype.val : U → X) (𝓝 i), f t = f b := by
      apply eventually_comap.mpr
      filter_upwards [ho.mem_nhds hi] with v hv t ht
      have hj := (hc.joinedIn b hb t (show t.val ∈ V from ht ▸ hv)).joined
      exact propext ⟨fun h' ↦ Joined.trans h' hj.symm, fun h' ↦ Joined.trans h' hj⟩
    have := h.neBot i
    refine ⟨f b, he, fun c hc' ↦ ?_⟩
    obtain ⟨_, h₁, h₂⟩ := (he.and hc').exists
    exact h₂.symm.trans h₁
  let g : X → Prop := fun i ↦ (hs i).choose
  have hg : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro i
    filter_upwards [eventually_eventually_nhds.mpr
      (eventually_comap.mp (hs i).choose_spec.1)] with j hj
    exact (hs j).unique (hs j).choose_spec.1 (eventually_comap.mpr hj)
  have he (t : U) : f t = g t.val :=
    (eventually_comap.mp (hs t.val).choose_spec.1).self_of_nhds t rfl
  have hh : f y = f z := (he y).trans ((hg.apply_eq_of_isPreconnected
    isPreconnected_univ (mem_univ _) (mem_univ _)).trans (he z).symm)
  exact hh.mp (Joined.refl y)

end ComplexGeometry.HasConnectedTrace
