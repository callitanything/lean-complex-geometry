module

public import ComplexGeometry.Manifold.Embedding.EmbeddedAtlas

/-!
# Identifying a parametrized embedded submanifold with its image
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.EmbeddedAtlas

variable {E F G M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Y] [ChartedSpace G Y]
  {S : Set M} (A : EmbeddedAtlas F E S) {i : Y → M}

/-- A holomorphic embedding onto the given subset whose inverse admits
local holomorphic extensions is a biholomorphism for any embedded atlas. -/
def parametrizationEquiv (hi : IsEmbedding i) (hd : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ,E) ∞ i)
    (he : range i = S)
    (hr : ∀ y, ∃ r : M → Y, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,G) ∞ r (i y) ∧
      r ∘ i =ᶠ[𝓝 y] id) :
    letI := A.chartedSpace
    Y ≃ₘ^∞⟮𝓘(ℂ,G),𝓘(ℂ,F)⟯ S := by
  letI := A.chartedSpace
  let e : Y ≃ₜ S := hi.toHomeomorph.trans (Homeomorph.setCongr he)
  refine ⟨e.toEquiv, A.contMDiff_iff.mpr hd, ?_⟩
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  obtain ⟨r,ha,hri⟩ := hr y
  have hv := A.contMDiff_val (e y)
  have h : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,G) ∞ (r ∘ Subtype.val : S → Y) (e y) :=
    ha.comp (e y) hv
  apply h.congr_of_eventuallyEq
  have hlim : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
    simpa only [e.symm_apply_apply] using e.symm.continuous.tendsto (e y)
  filter_upwards [hlim.eventually hri] with z hz
  change e.symm z = r z.val
  have hz' : (e (e.symm z)).val = z.val := congrArg Subtype.val (e.apply_symm_apply z)
  exact hz.symm.trans (congrArg r hz')

end ComplexGeometry.EmbeddedAtlas
