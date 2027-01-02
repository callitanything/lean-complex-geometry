module

import ComplexGeometry.Fibration.Stein.RankOne.ScalarFiber
public import ComplexGeometry.Fibration.Stein.RankOne.ScalarSlice

/-!
# A compact neighborhood of a fiber within a scalar slice
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.FiberComponentSpace.ScalarSlice

open Module Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable {p : X → B} (D : ScalarSlice E p)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

variable [TopologicalSpace B] [T3Space B] [CompactSpace X] (hp : IsProperMap p)

include hp in
theorem exists_compact_slice (x : D.domain) :
    ∃ (A : Opens X) (K : Set D.domain), x.val ∈ A ∧
      (∀ y z, y ∈ A → p z = p y → z ∈ A) ∧ (A : Set X) ⊆ D.domain ∧
      IsCompact K ∧ (Subtype.val ⁻¹' (A : Set X)) ⊆ K ∧
      ∀ y ∈ K, D.coord y = D.coord x → y.val ∈ A := by
  obtain ⟨N,hN,hxN,hND,hiso⟩ := D.exists_neighborhood x
  let W := (p '' Nᶜ)ᶜ
  have hW : IsOpen W := (hp.isClosedMap _ hN.isClosed_compl).isOpen_compl
  have hxW : p x.val ∈ W := by
    rintro ⟨y,hy,he⟩
    exact hy (hxN he)
  have hsub : p ⁻¹' W ⊆ N := fun y hy ↦ by_contra fun hn ↦ hy ⟨y,hn,rfl⟩
  obtain ⟨V,hV,hxV,hVW⟩ := isCompact_singleton.exists_isOpen_closure_subset
    (hW.mem_nhdsSet.mpr (singleton_subset_iff.mpr hxW))
  let A : Opens X := ⟨p ⁻¹' V,hV.preimage hp.continuous⟩
  let K := (Subtype.val : D.domain → X) ⁻¹' (p ⁻¹' closure V)
  have hKN : p ⁻¹' closure V ⊆ N := (preimage_mono hVW).trans hsub
  refine ⟨A,K,hxV rfl,?_,(preimage_mono subset_closure).trans (hKN.trans hND),?_,
    preimage_mono (preimage_mono subset_closure),?_⟩
  · intro y z hy hz
    change p z ∈ V
    rw [hz]
    exact hy
  · apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [show (Subtype.val : D.domain → X) '' K = p ⁻¹' closure V from
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact hKN.trans hND)]
    exact (isClosed_closure.preimage hp.continuous).isCompact
  · intro y hy he
    change p y.val ∈ V
    rw [hiso y (hKN hy) he]
    exact hxV rfl

end ComplexGeometry.FiberComponentSpace.ScalarSlice
