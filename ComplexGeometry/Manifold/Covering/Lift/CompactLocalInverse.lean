module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Extending a local diffeomorphism around a compact set

A map injective on a compact set and locally biholomorphic there
induces a biholomorphism of neighbourhoods of that set and its image.
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] [Nonempty X] {f : X → Y} {U : Set X}

theorem exists_partialDiffeomorph_of_injOn (ho : IsOpen U) (hi : InjOn f U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x) :
    ∃ D : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) X Y ∞, D.source = U ∧ ⇑D = f := by
  let d := hi.toPartialEquiv f U
  have hn (x : X) (hx : x ∈ U) :
      ∀ᶠ y in 𝓝 (f x), (hf x hx).localInverse y ∈ U ∧ f ((hf x hx).localInverse y) = y := by
    have h := hf x hx
    have he := h.localInverse_left_inv h.localInverse_mem_target
    have hu := h.continuousAt_localInverse.preimage_mem_nhds
      (ho.mem_nhds (show h.localInverse (f x) ∈ U by rwa [he]))
    exact Filter.Eventually.and hu h.localInverse_eventuallyEq_right
  have ht : IsOpen d.target := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    filter_upwards [hn x hx] with y hy
    exact ⟨_,hy⟩
  have hg : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ d.symm d.target := by
    rintro _ ⟨x,hx,rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (hf x hx).contMDiffAt_localInverse.congr_of_eventuallyEq
    filter_upwards [hn x hx] with y hy
    have hm : y ∈ d.target := ⟨_,hy⟩
    exact hi (d.map_target hm) hy.1 ((d.right_inv hm).trans hy.2.symm)
  let D : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) X Y ∞ :=
    { toPartialEquiv := d
      open_source := ho
      open_target := ht
      contMDiffOn_toFun := fun x hx ↦ (hf x hx).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := hg }
  exact ⟨D,rfl,rfl⟩

theorem exists_partialDiffeomorph_of_compact [T2Space Y] {K : Set X}
    (hk : IsCompact K) (hi : InjOn f K)
    (hf : ∀ x ∈ K, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x) :
    ∃ D : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) X Y ∞, K ⊆ D.source ∧ ⇑D = f := by
  obtain ⟨U,ho,hkU,hU⟩ := hi.exists_isOpen_superset hk
    (fun x hx ↦ (hf x hx).contMDiffAt.continuousAt) (by
      intro x hx
      obtain ⟨D,hxD,heq⟩ := hf x hx
      exact ⟨D.source,D.open_source.mem_nhds hxD,fun u hu v hv h ↦
        D.toPartialEquiv.injOn hu hv ((heq hu).symm.trans (h.trans (heq hv)))⟩)
  let V := {x | IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x}
  have hv : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨D,hx,hD⟩
    filter_upwards [D.open_source.mem_nhds hx] with y hy
    exact ⟨D,hy,hD⟩
  obtain ⟨D,hs,he⟩ := exists_partialDiffeomorph_of_injOn (ho.inter hv)
    (hU.mono inter_subset_left) (fun _ hx ↦ hx.2)
  exact ⟨D,by rw [hs]; exact subset_inter hkU (fun _ hx ↦ hf _ hx),he⟩

end ComplexGeometry
