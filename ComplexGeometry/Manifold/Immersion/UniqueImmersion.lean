module

import ComplexGeometry.Manifold.Embedding.EmbeddingSlice
import ComplexGeometry.Manifold.Open.OpenInclusion
import ComplexGeometry.Manifold.Immersion.ImmersionRetraction
public import ComplexGeometry.Manifold.Immersion.ImmersionSlice

/-!
# A smooth slice at an immersive singleton fiber of a closed map
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]
variable [T2Space M]

include hi

theorem exists_open_isEmbedding_of_injective_mfderiv
    (hd : Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b)) :
    ∃ V : Opens B, b ∈ V ∧ Topology.IsEmbedding (fun z : V ↦ i z.val) := by
  obtain ⟨r,_,_,hr⟩ := exists_local_leftInverse_of_injective_mfderiv hi hd
  obtain ⟨W,hW,ho,hb⟩ := mem_nhds_iff.mp hr
  let := FiniteDimensional.proper ℂ F
  let := ChartedSpace.locallyCompactSpace F B
  obtain ⟨K,hK,hb',hle⟩ := exists_compact_subset ho hb
  let := isCompact_iff_compactSpace.mp hK
  let V : Opens B := ⟨interior K,isOpen_interior⟩
  let j : V → K := fun z ↦ ⟨z.val,interior_subset z.property⟩
  have hj : Topology.IsEmbedding j :=
    (Topology.IsEmbedding.subtypeVal.of_comp_iff (f := j)).mp
      V.isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  let f : K → M := fun z ↦ i z.val
  have hf : Continuous f := hi.continuous.comp continuous_subtypeVal
  have hfi : Injective f := by
    intro a c h
    apply Subtype.ext
    exact (hW (hle a.property)).symm.trans ((congrArg r h).trans (hW (hle c.property)))
  exact ⟨V,hb',(hf.isClosedEmbedding hfi).isEmbedding.comp hj⟩

theorem isHolomorphicSliceAt_of_unique_immersion {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℂ D] [FiniteDimensional ℂ D] (e : E ≃ₗ[ℂ] F × D) (hc : IsClosedMap i)
    (hu : ∀ c, i c = i b → c = b) (hd : Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b)) :
    IsHolomorphicSliceAt F D E (range i) (i b) := by
  obtain ⟨V,hv,he⟩ := exists_open_isEmbedding_of_injective_mfderiv hi hd
  let a : V := ⟨b,hv⟩
  let j : V → B := Subtype.val
  have hj := isLocalDiffeomorph_openVal 𝓘(ℂ,F) V a
  have hi' : Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) (i ∘ j) a) := by
    rw [mfderiv_comp a ((hi _).mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
    exact hd.comp (hj.mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨c,hc',hz⟩ := isHolomorphicSliceAt_of_embedding e (hi.comp contMDiff_subtypeVal) he hi'
  have ht := hc.eventually_nhds_fiber (p := fun z ↦ z ∈ V) (i b)
    (fun z hz ↦ V.isOpen.mem_nhds ((hu z hz).symm ▸ hv))
  refine ⟨c,hc',?_⟩
  filter_upwards [ht,hz] with y hy hy'
  refine Iff.trans ?_ hy'
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨⟨z,hy z rfl⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,rfl⟩

end ComplexGeometry
