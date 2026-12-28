-- Adapted for Lean 4.37.0. See vendor/README.md and scripts/vendor/anns.py.
module

public import Mathlib.Topology.ShrinkingLemma
public import ANNS.ChapterI.TriangulatedGoodCover

/-! # Two facts on coordinates and compact faces of a simplicial realization
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Filter Topology TopologicalSpace Metric

namespace ANNS.GreeneWu
open SimplicialStars
open scoped Classical

namespace Stars
variable {ι : Type*} {L : PreAbstractSimplicialComplex ι}

theorem le_one {s : Finset ι} {x : ι → ℝ} (hx : x ∈ closedFace s) (i : ι) :
    x i ≤ 1 := by
  by_cases hi : i ∈ s
  · exact (Finset.single_le_sum (f := x) (fun j _ ↦ hx.1 j) hi).trans_eq hx.2.2
  · rw [hx.2.1 _ hi]; exact zero_le_one

theorem compact_face (s : L.faces) : IsCompact (closedFaceIn L s) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have he : Subtype.val '' closedFaceIn L s = closedFace s.val := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy,
      fun hx ↦ ⟨⟨x,s.val,s.property,hx⟩,hx,rfl⟩⟩
  rw [he]
  have h : closedFace s.val = {x : ι → ℝ | ∀ j,x j ∈ Icc (0:ℝ) 1} ∩
      (⋂ i ∈ (s.val : Set ι)ᶜ,{x | x i = 0}) ∩ {x | ∑ i ∈ s.val,x i = 1} := by
    ext x
    simp only [mem_inter_iff,mem_ofPred_eq,mem_iInter,mem_compl_iff,Finset.mem_coe]
    exact ⟨fun hx ↦ ⟨⟨fun j ↦ ⟨hx.1 j,le_one hx j⟩,hx.2.1⟩,hx.2.2⟩,
      fun hx ↦ ⟨fun i ↦ (hx.1.1 i).1,hx.1.2,hx.2⟩⟩
  rw [h]
  exact ((isCompact_pi_infinite (fun _ ↦ isCompact_Icc)).inter_right
    (isClosed_iInter (fun i ↦ isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply i)
      continuous_const))).inter_right (isClosed_eq (by fun_prop) continuous_const)

end Stars

end ANNS.GreeneWu
