module

import ComplexGeometry.Manifold.Embedding.SliceCoordinates
import ComplexGeometry.Manifold.Open.OpenRestriction
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface

/-!
# Finite disjoint unions of smooth hypersurfaces and their restrictions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped Function

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace E X]
  {S T : Set X} {x : X} {ι : Type*}

theorem IsHolomorphicSliceAt.congr (h : IsHolomorphicSliceAt F ℂ E S x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ T ↔ y ∈ S) : IsHolomorphicSliceAt F ℂ E T x := by
  obtain ⟨c,hx,hc⟩ := h
  refine ⟨c,hx,?_⟩
  filter_upwards [he,hc] with y ha hb
  exact ha.trans hb

theorem IsSmoothHypersurface.preimage_open (h : IsSmoothHypersurface F E S) (U : Opens X) :
    IsSmoothHypersurface F E ((Subtype.val : U → X) ⁻¹' S) :=
  ⟨h.closed.preimage continuous_subtypeVal,fun y hy ↦
    (h.slice y.val hy).comap (isLocalDiffeomorph_subtypeVal U y) (Eventually.of_forall fun _ ↦ Iff.rfl)⟩

theorem eventually_mem_iUnion_of_disjoint [Finite ι] {A : ι → Set X}
    (hc : ∀ i, IsClosed (A i)) (hd : Pairwise (Disjoint on A)) {i : ι} (hx : x ∈ A i) :
    ∀ᶠ y in 𝓝 x, y ∈ ⋃ j, A j ↔ y ∈ A i := by
  have he : ∀ᶠ y in 𝓝 x, ∀ j, i ≠ j → y ∉ A j := by
    apply eventually_all.mpr
    intro j
    by_cases hj : i = j
    · exact Eventually.of_forall fun _ h ↦ (h hj).elim
    exact ((hc j).isOpen_compl.eventually_mem (disjoint_left.mp (hd hj) hx)).mono fun _ h _ ↦ h
  filter_upwards [he] with y hy
  rw [mem_iUnion]
  refine ⟨?_, fun h ↦ ⟨i,h⟩⟩
  rintro ⟨j,hj⟩
  exact (show i = j from by_contra fun h ↦ hy j h hj).symm ▸ hj

theorem IsSmoothHypersurface.iUnion_of_disjoint [Finite ι] {A : ι → Set X}
    (h : ∀ i, IsSmoothHypersurface F E (A i)) (hd : Pairwise (Disjoint on A)) :
    IsSmoothHypersurface F E (⋃ i, A i) := by
  have hc := fun i ↦ (h i).closed
  refine ⟨isClosed_iUnion_of_finite hc,fun x hx ↦ ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact ((h i).slice x hi).congr (eventually_mem_iUnion_of_disjoint hc hd hi)

end ComplexGeometry
