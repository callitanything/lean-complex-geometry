module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Locally constant functions near a dense subset with connected traces
-/

@[expose] public section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- Every point has arbitrarily small open neighborhoods meeting the
subset in a nonempty path-connected set. -/
def HasConnectedTrace (U : Set X) : Prop :=
  ∀ x : X, ∀ V ∈ 𝓝 x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
    IsPathConnected ((Subtype.val : U → X) ⁻¹' W)

namespace HasConnectedTrace

variable (h : HasConnectedTrace U)
include h

theorem dense : Dense U := by
  rw [dense_iff_closure_eq, eq_univ_iff_forall]
  intro x
  apply mem_closure_iff_nhds.mpr
  intro V hV
  obtain ⟨W, hW, hx, hWV, hconn⟩ := h x V hV
  obtain ⟨z, hz⟩ := hconn.nonempty
  exact ⟨z.val, hWV hz, z.property⟩

theorem neBot (x : X) : (comap (Subtype.val : U → X) (𝓝 x)).NeBot := by
  apply Filter.comap_neBot_iff.mpr
  intro V hV
  obtain ⟨W, hW, hx, hWV, hconn⟩ := h x V hV
  obtain ⟨z, hz⟩ := hconn.nonempty
  exact ⟨z, hWV hz⟩

theorem germ {Y : Type*} (f : U → Y) {x : X}
    (hf : ∀ᶠ z in comap (Subtype.val : U → X) (𝓝 x), ∀ᶠ y in 𝓝 z, f y = f z) :
    ∃! a : Y, ∀ᶠ z in comap (Subtype.val : U → X) (𝓝 x), f z = a := by
  obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp (eventually_comap.mp hf)
  obtain ⟨W, hWo, hxW, hWV, hconn⟩ := h x V (hVo.mem_nhds hxV)
  let S : Set U := (Subtype.val : U → X) ⁻¹' W
  let F : S → Y := fun z => f z.val
  have hloc : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq F).mpr
    intro z
    have hz : ∀ᶠ y in 𝓝 z.val, f y = f z.val := hVsub (hWV z.property) z.val rfl
    have ht := continuous_subtypeVal.continuousAt.tendsto.eventually hz
    exact ht
  have hS : IsPreconnected S := hconn.isConnected.isPreconnected
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  obtain ⟨z, hz⟩ := hconn.nonempty
  let z₀ : S := ⟨z, hz⟩
  have hconst (w : S) : F w = F z₀ :=
    hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  have hev : ∀ᶠ w in comap (Subtype.val : U → X) (𝓝 x), f w = f z := by
    apply eventually_comap.mpr
    filter_upwards [hWo.mem_nhds hxW] with y hy w hw
    have hw' : w ∈ S := by
      change w.val ∈ W
      rw [hw]
      exact hy
    exact hconst ⟨w, hw'⟩
  refine ⟨f z, hev, ?_⟩
  intro a ha
  let : (comap (Subtype.val : U → X) (𝓝 x)).NeBot := h.neBot x
  obtain ⟨w, hw, hw'⟩ := (ha.and hev).exists
  exact hw.symm.trans hw'

end HasConnectedTrace

end ComplexGeometry
