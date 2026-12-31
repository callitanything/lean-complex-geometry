module

public import ANNS.ChapterI.FiniteCompactPieces
public import ANNS.ChapterI.CousinQuotient
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Algebra.ConstMulAction

/-! # Proper maps from multiplier coverings -/

public section

open Function Set Topology

namespace ANNS.CousinData.Cocycle

variable {ι X G Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [Group G] [TopologicalSpace G] [ContinuousSMul G G]
  [TopologicalSpace Z] [T2Space Z] [CompactlyCoherentSpace Z] [MulAction G Z]
  [ProperlyDiscontinuousSMul G Z] (c : Cocycle ι X G)
  (u : ∀ i, c.U i → Z) (hu : ∀ i, Continuous (u i))
  (F : C(c.TotalSpace (F := G), Z))
  (hF : ∀ i (x : c.U i) (g : G), F (c.chartLift i (x,g)) = g • u i x)

include hu hF in
/-- A developed map over a compact base is proper when its multiplier action is properly discontinuous. -/
theorem proper_of_compact_base : IsProperMap F := by
  classical
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨F.continuous, ?_⟩
  intro A hA
  have hc : (Set.univ : Set X) ⊆ ⋃ i, c.U i := by
    intro x hx
    obtain ⟨i,hi⟩ := c.cover x
    exact mem_iUnion.mpr ⟨i,hi⟩
  let P := Classical.choice (ANNS.FiniteCompactPieces.exists_of_isCompact
    (isCompact_univ : IsCompact (Set.univ : Set X)) c.isOpen_U hc)
  let V (i : P.Index) : Set (c.U (P.chart i)) := Subtype.val ⁻¹' P.piece i
  have hV (i : P.Index) : IsCompact (V i) := by
    apply IsEmbedding.subtypeVal.isInducing.isCompact_preimage' (P.compact i)
    intro x hx
    exact ⟨⟨x,(P.subset i hx).2⟩,rfl⟩
  let S (i : P.Index) : Set G := {g | ((g • ·) '' (u (P.chart i) '' V i) ∩ A).Nonempty}
  have hS (i : P.Index) : (S i).Finite :=
    finite_disjoint_inter_image ((hV i).image (hu _)) hA
  let W : Set (c.TotalSpace (F := G)) := ⋃ i : P.Index, ⋃ g : S i,
    c.chartLift (P.chart i) '' (V i ×ˢ {g.val})
  have hW : IsCompact W := by
    apply isCompact_iUnion
    intro i
    have : Finite (S i) := (hS i).to_subtype
    apply isCompact_iUnion
    intro g
    exact ((hV i).prod isCompact_singleton).image (c.continuous_chartLift _)
  have hclosed : IsClosed (F ⁻¹' A) := hA.isClosed.preimage F.continuous
  apply hW.of_isClosed_subset hclosed
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (P.covers (Set.mem_univ (c.projection y)))
  have hchart : c.projection y ∈ c.U (P.chart i) := (P.subset i hi).2
  let p := c.chartHomeomorph (P.chart i) ⟨y,hchart⟩
  have hp : c.chartLift (P.chart i) p = y :=
    congrArg Subtype.val ((c.chartHomeomorph (P.chart i)).symm_apply_apply ⟨y,hchart⟩)
  have hpx : p.1 ∈ V i := by
    change p.1.val ∈ P.piece i
    have he : p.1.val = c.projection y := by
      change (c.localTrivialization (P.chart i) y).1 = c.projection y
      exact (c.localTrivialization (P.chart i)).coe_fst
        ((c.localTrivialization (P.chart i)).mem_source.mpr hchart)
    rw [he]
    exact hi
  have hpg : p.2 ∈ S i := by
    refine ⟨p.2 • u (P.chart i) p.1, ⟨u (P.chart i) p.1, ⟨p.1,hpx,rfl⟩,rfl⟩, ?_⟩
    rw [← hF, hp]
    exact hy
  apply mem_iUnion.mpr
  refine ⟨i, mem_iUnion.mpr ⟨⟨p.2,hpg⟩, ?_⟩⟩
  exact ⟨p, ⟨hpx, rfl⟩, hp⟩

end ANNS.CousinData.Cocycle
