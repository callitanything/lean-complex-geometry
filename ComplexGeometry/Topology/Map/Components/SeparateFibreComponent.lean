module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Separating a connected component of a compact fibre
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

open Topology TopologicalSpace

variable {X B : Type*} [TopologicalSpace X]
  [TopologicalSpace B] {p : X → B}


theorem isCompact_fibre_component (hp : IsProperMap p) (x : X) :
    IsCompact (connectedComponentIn (p ⁻¹' {p x}) x) := by
  have := isCompact_iff_compactSpace.mp (hp.isCompact_preimage (isCompact_singleton (x := p x)))
  rw [connectedComponentIn_eq_image (show x ∈ p ⁻¹' {p x} from rfl)]
  exact isClosed_connectedComponent.isCompact.image continuous_subtypeVal

/-- The chosen neighbourhood and a disjoint open set cover a whole
tube. This allows arbitrary further shrinking of the base. -/
theorem exists_separation_fibre_component [T2Space X] (hp : IsProperMap p) (x : X)
    [LocallyConnectedSpace ↥(p ⁻¹' {p x})] {N : Set X} (hN : IsOpen N)
    (hn : connectedComponentIn (p ⁻¹' {p x}) x ⊆ N) :
    ∃ U W : Set X, IsOpen U ∧ IsOpen W ∧ Disjoint U W ∧ U ⊆ N ∧
      U ∩ p ⁻¹' {p x} = connectedComponentIn (p ⁻¹' {p x}) x ∧
      ∀ᶠ b in 𝓝 (p x), p ⁻¹' {b} ⊆ U ∪ W := by
  let T := p ⁻¹' {p x}
  let a : T := ⟨x,rfl⟩
  let F := connectedComponent a
  let Y := (Subtype.val : T → X) '' F
  let Z := (Subtype.val : T → X) '' Fᶜ
  have : CompactSpace T := isCompact_iff_compactSpace.mp (hp.isCompact_preimage isCompact_singleton)
  have hY : Y = connectedComponentIn T x := (connectedComponentIn_eq_image a.property).symm
  have hclosed : IsCompact Y := isClosed_connectedComponent.isCompact.image continuous_subtypeVal
  have hother : IsCompact Z :=
    isOpen_connectedComponent.isClosed_compl.isCompact.image continuous_subtypeVal
  have hdis : Disjoint Y Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,h⟩
    exact hz (Subtype.val_injective h ▸ hy)
  obtain ⟨V,W,hV,hW,hYV,hZW,hvw⟩ := SeparatedNhds.of_isCompact_isCompact hclosed hother hdis
  let U := V ∩ N
  have hU : IsOpen U := hV.inter hN
  have hsub : Y ⊆ U := subset_inter hYV (hY ▸ hn)
  have hcov : T ⊆ U ∪ W := by
    intro z hz
    by_cases h : (⟨z,hz⟩ : T) ∈ F
    · exact Or.inl (hsub ⟨⟨z,hz⟩,h,rfl⟩)
    · exact Or.inr (hZW ⟨⟨z,hz⟩,h,rfl⟩)
  refine ⟨U,W,hU,hW,hvw.mono_left inter_subset_left,inter_subset_right,?_,?_⟩
  · rw [← hY]
    refine Subset.antisymm ?_ (subset_inter hsub (image_subset_range _ _ |>.trans ?_))
    · intro z hz
      have h : (⟨z,hz.2⟩ : T) ∈ F := by
        by_contra hn'
        exact Set.disjoint_left.mp hvw hz.1.1 (hZW ⟨⟨z,hz.2⟩,hn',rfl⟩)
      exact ⟨⟨z,hz.2⟩,h,rfl⟩
    · exact fun _ ⟨w,hw⟩ ↦ hw ▸ w.property
  · exact hp.isClosedMap.eventually_nhds_fiber (p := fun z ↦ z ∈ U ∪ W) (p x)
      (fun _ hz ↦ (hU.union hW).mem_nhds (hcov hz))

end ComplexGeometry
