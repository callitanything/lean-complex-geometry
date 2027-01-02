module

import ComplexGeometry.Fibration.Stein.RankOne.CompactSlice
public import ComplexGeometry.Fibration.Stein.RankOne.ScalarSlice
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Restriction to a proper scalar map on a saturated open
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
theorem exists_proper_slice (x : D.domain) :
    ∃ (W : Opens X) (i : W ≤ D.domain) (V : Opens ℂ) (q : W → V),
      x.val ∈ W ∧ (∀ y z, y ∈ W → p z = p y → z ∈ W) ∧
      (∀ y, (q y).val = D.coord (Set.inclusion i y)) ∧
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧ IsOpenMap q ∧ IsProperMap q := by
  obtain ⟨A,K,hxA,hA,hAD,hK,hAK,hcenter⟩ := D.exists_compact_slice hp x
  let S : Set D.domain := Subtype.val ⁻¹' (A : Set X)
  have hS : IsOpen S := A.isOpen.preimage continuous_subtypeVal
  let V : Opens ℂ := ⟨(D.coord '' (K \ S))ᶜ,
    ((hK.diff hS).image D.holomorphic.continuous).isClosed.isOpen_compl⟩
  have hv : D.coord x ∈ V := by
    rintro ⟨y,⟨hy,hn⟩,he⟩
    exact hn (hcenter y hy he)
  let I : Set D.domain := S ∩ D.coord ⁻¹' (V : Set ℂ)
  have hI : IsOpen I := hS.inter (V.isOpen.preimage D.holomorphic.continuous)
  let W : Opens X := ⟨Subtype.val '' I,D.domain.isOpenEmbedding'.isOpenMap _ hI⟩
  have i : W ≤ D.domain := by rintro _ ⟨z,_,rfl⟩; exact z.property
  let j : W → D.domain := Set.inclusion i
  have hj : IsOpenEmbedding j := IsOpenEmbedding.inclusion i
    (W.isOpen.preimage continuous_subtypeVal)
  have hjI (y : W) : j y ∈ I := by
    obtain ⟨z,hz,he⟩ := y.property
    exact (show z = j y from Subtype.ext he) ▸ hz
  let q : W → V := fun y ↦ ⟨D.coord (j y),(hjI y).2⟩
  have hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q := fun y ↦
    (ContMDiffAt.subtypeVal_comp_iff V q y).mp
      ((D.holomorphic.comp (contMDiff_inclusion i)) y)
  refine ⟨W,i,V,q,⟨x,⟨hxA,hv⟩,rfl⟩,?_,fun _ ↦ rfl,hq,
    (D.isOpenMap.comp hj.isOpenMap).codRestrict _,?_⟩
  · rintro _ z ⟨y,⟨hy,hyV⟩,rfl⟩ he
    let t : D.domain := ⟨z,D.saturated y z y.property he⟩
    refine ⟨t,⟨hA y z hy he,?_⟩,rfl⟩
    change D.coord t ∈ V
    rw [D.factor y t he]
    exact hyV
  · let := V.isOpen.locallyCompactSpace
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hq.continuous,?_⟩
    intro L hL
    apply hj.isEmbedding.isCompact_iff.mpr
    have he : j '' (q ⁻¹' L) = K ∩ D.coord ⁻¹' (Subtype.val '' L) := by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨hAK (hjI y).1,q y,hy,rfl⟩
      · rintro ⟨hz,⟨v,hvL,hv⟩⟩
        have hzV : D.coord z ∈ V := hv ▸ v.property
        have hzS : z ∈ S := by_contra fun hn ↦ hzV ⟨z,⟨hz,hn⟩,rfl⟩
        let y : W := ⟨z,⟨z,⟨hzS,hzV⟩,rfl⟩⟩
        have hzy : j y = z := Subtype.ext rfl
        have hvy : v = q y := Subtype.ext (hv.trans (congrArg D.coord hzy.symm))
        exact ⟨y,show q y ∈ L from hvy ▸ hvL,hzy⟩
    rw [he]
    exact hK.inter_right ((hL.image continuous_subtypeVal).isClosed.preimage D.holomorphic.continuous)

end ComplexGeometry.FiberComponentSpace.ScalarSlice
