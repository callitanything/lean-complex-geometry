module

public import ComplexGeometry.LineBundle.Root.Component.Basic
public import ComplexGeometry.LineBundle.Root.Pullback

/-!
# Pullback of a specified component of a root covering

A connected inverse image inside the component ensures that restricting
to the embedded base and taking this component commute. In particular
the concrete subgroup of the roots of unity remains unchanged.
-/

@[expose] public noncomputable section

open Function Set MulAction TopologicalSpace
open scoped Manifold ContDiff Pointwise

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] {f : X → M}
  (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f)
  (a : ((L.pullback hf).Root (pullbackFrame hf s) hn (fun x ↦ hs (f x))))
  (he : Topology.IsEmbedding f)
  (hc : IsPreconnected (componentBase (fromPullback hf a) ⁻¹' Set.range f))

include he hc

theorem preimage_component_fromPullback :
    fromPullback hf ⁻¹' connectedComponent (fromPullback hf a) = connectedComponent a := by
  let F := fromPullback (s := s) (hn := hn) (hs := hs) hf
  let S := F ⁻¹' connectedComponent (F a)
  have hC : IsPreconnected ((Subtype.val : component (F a) → L.Root s hn hs) ''
      (componentBase (F a) ⁻¹' Set.range f)) := hc.image _ continuous_subtypeVal.continuousOn
  have himage : F '' S = (Subtype.val : component (F a) → L.Root s hn hs) ''
      (componentBase (F a) ⁻¹' Set.range f) := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨F x, hx⟩, ⟨x.base, rfl⟩, rfl⟩
    · rintro ⟨⟨r, hr⟩, ⟨x, hx⟩, rfl⟩
      have hmem : r ∈ Set.range F := by
        rw [range_fromPullback hf]
        exact ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := hmem
      exact ⟨y, hr, rfl⟩
  have hS : IsPreconnected S := (isEmbedding_fromPullback hf he).isInducing.isPreconnected_image.mp
    (himage.symm ▸ hC)
  apply Set.Subset.antisymm
  · exact hS.subset_connectedComponent (by exact mem_connectedComponent)
  · exact (continuous_fromPullback hf).mapsTo_connectedComponent a

theorem componentGroup_fromPullback :
    componentGroup (fromPullback hf a) = componentGroup a := by
  apply Subgroup.ext
  intro g
  change g ∈ stabilizer (rootsOfUnity n ℂ) (connectedComponent (fromPullback hf a)) ↔
    g ∈ stabilizer (rootsOfUnity n ℂ) (connectedComponent a)
  rw [mem_componentStabilizer_iff ⟨fromPullback hf a, mem_connectedComponent⟩,
    mem_componentStabilizer_iff ⟨a, mem_connectedComponent⟩]
  change g • fromPullback hf a ∈ connectedComponent (fromPullback hf a) ↔ g • a ∈ connectedComponent a
  rw [← fromPullback_smul, ← preimage_component_fromPullback hf a he hc]
  rfl

/-- The component on the new base is exactly the inverse image in the
chosen component upstairs. -/
def componentPullbackHomeomorph (he : Topology.IsEmbedding f)
    (hc : IsPreconnected (componentBase (fromPullback hf a) ⁻¹' Set.range f)) :
    component a ≃ₜ ↥(componentBase (fromPullback hf a) ⁻¹' Set.range f) :=
  (show Topology.IsEmbedding
    (fun x : component a ↦ (⟨⟨fromPullback hf x.val, by
      change x.val ∈ fromPullback hf ⁻¹' connectedComponent (fromPullback hf a)
      rw [preimage_component_fromPullback hf a he hc]
      exact x.property
    ⟩, ⟨x.val.base, rfl⟩⟩ : ↥(componentBase (fromPullback hf a) ⁻¹' Set.range f))) from by
      apply (Topology.IsEmbedding.of_comp_iff
        (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)).mp
      exact (isEmbedding_fromPullback hf he).comp Topology.IsEmbedding.subtypeVal
  ).toHomeomorphOfSurjective (by
    intro y
    have hy : y.val.val ∈ Set.range (fromPullback (s := s) (hn := hn) (hs := hs) hf) := by
      rw [range_fromPullback hf]
      exact y.property
    obtain ⟨r, hr⟩ := hy
    have hrcomp : r ∈ connectedComponent a := by
      apply (preimage_component_fromPullback hf a he hc).subset
      change fromPullback hf r ∈ connectedComponent (fromPullback hf a)
      rw [hr]
      exact y.val.property
    refine ⟨⟨r, hrcomp⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hr
  )

@[simp]
theorem componentPullbackHomeomorph_val (x : component a) :
    (componentPullbackHomeomorph hf a he hc x).val.val = fromPullback hf x.val := by
  rfl

end ComplexGeometry.LineCocycle.Root
