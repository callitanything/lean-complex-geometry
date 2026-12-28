/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/Cell/Comparison.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.Morse.Cell.Attachment
public import TauCeti.Geometry.Manifold.Morse.Cell.Map
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import TauCeti.Analysis.Real.Sqrt
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# The handle-to-cell comparison across a critical level

Let `f` be a continuous function on `M` and let `φ i` be finitely many charts with values in
`ℝⁿ`, with pairwise disjoint sources, in which `f` has the normal form

`f = c - Σ_{j < k i} yⱼ² + Σ_{j ≥ k i} yⱼ²`,

and whose targets contain the closed negative-coordinate disc of radius `√ε`. Each chart carries the
characteristic map `χᵢ : (D^{k i}, ∂D^{k i}) → (M_{c+ε}, M_{c-ε})`, `w ↦ φ i⁻¹(√ε • (w, 0))`, of its
cell, and its attaching map `αᵢ : ∂D^{k i} → M_{c-ε}`
(`OpenPartialHomeomorph.morseCharacteristicMap` and `OpenPartialHomeomorph.morseAttachingMap`),
where `M_a = {f ≤ a}`.

This file forms the space `M_{c-ε} ∪_α ⨆ᵢ D^{k i}` obtained by attaching one disc along each `αᵢ`,
as a pushout in `TopCat` (`TauCeti.morseCellAttachment`), and the comparison map

`Φ : M_{c-ε} ∪_α ⨆ᵢ D^{k i} → M_{c+ε}`

induced on the pushout by the inclusion of the lower sublevel and the characteristic maps
(`TauCeti.morseCellComparison`). When `M` is Hausdorff, `f` is continuous, `ε > 0` and the
charts have pairwise disjoint sources, `Φ` is a closed embedding: it is injective because the open
discs are carried into the disjoint chart sources and off the lower sublevel, and closed because
the lower sublevel is closed and the discs are compact. Its image is the lower sublevel together
with the cells `{‖φ i x‖² ≤ ε, (φ i x)ⱼ = 0 for j ≥ k i}`.

Milnor's cell attachment theorem (`TauCeti.exists_sublevel_union_cells_deformation`) strong
deformation retracts `M_{c+ε}` onto exactly this image when `f` is smooth, the charts are smooth
and their targets contain the closed ball of radius `√(2ε)`, and the band `f⁻¹[c - ε, c + ε]` is
compact with its critical points in the charts. Transported along `Φ`, this gives a map
`g : M_{c+ε} → M_{c-ε} ∪_α ⨆ᵢ D^{k i}` with `g ∘ Φ = id` and a homotopy from `Φ ∘ g` to the
identity fixing the image of `Φ`, in particular the whole lower sublevel. So `Φ` is a homotopy
equivalence relative to `M_{c-ε}`; this is the form of the attachment in which a sublevel of a
Morse function is built from the previous one by attaching cells. The charts may have any indices,
including `0` (a disc attached along the empty sphere) and `n`, and several critical points on one
level are handled simultaneously.

## Main definitions

* `TauCeti.morseCellAttachment`: the space `M_{c-ε} ∪_α ⨆ᵢ D^{k i}`.
* `TauCeti.morseCellAttachmentIncl`, `TauCeti.morseCellAttachmentCell`: its inclusion of the lower
  sublevel and the characteristic maps of its cells.
* `TauCeti.morseCellAttachmentDesc`: the map out of `TauCeti.morseCellAttachment` induced by
  compatible maps on the lower sublevel and on the discs.
* `TauCeti.morseCellAttachmentProdDesc`: the map `I × (M_{c-ε} ∪_α ⨆ᵢ D^{k i}) → Y` induced by
  compatible maps on `I × M_{c-ε}` and on the cylinders `I × D^{k i}`.
* `TauCeti.morseCellAttachmentHomotopyRel`: a map `I × (M_{c-ε} ∪_α ⨆ᵢ D^{k i}) → Y` constant
  in time on a set of the lower sublevel, as a homotopy relative to that set.
* `TauCeti.morseCellComparison`: the comparison map `M_{c-ε} ∪_α ⨆ᵢ D^{k i} → M_{c+ε}`.
* `TauCeti.morseCellAttachmentIso`: when the attaching maps of two chart families agree strictly
  up to homeomorphisms `h i` of the discs, the homeomorphism between their cell attachments which
  is the identity on the lower sublevel and `h i` on the cells.

## Main results

* `TauCeti.isPushout_morseCellAttachment`: the pushout square defining the attachment.
* `TauCeti.isClosedEmbedding_morseCellComparison`: the comparison map is a closed embedding.
* `TauCeti.range_morseCellComparison`: its image is the lower sublevel together with the cells.
* `TauCeti.morseCellAttachmentIso_hom_comp_morseCellComparison`: when the characteristic maps
  are also strictly related, `χ₁ i = χ₀ i ∘ h i`, the strict reattachment homeomorphism
  intertwines the comparison maps.
* `TauCeti.exists_morseCellAttachment_deformation`: the comparison map is the inclusion of a
  strong deformation retract of `M_{c+ε}`.
* `TauCeti.IsMorse.exists_morseCellAttachment_deformation`: the same for a Morse function at any
  value `c` with a compact band (the cells are indexed by the critical points on the level), with
  the normalized Morse charts and the width `ε` supplied by
  `TauCeti.IsMorse.exists_admissible_morseCharts`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and Remark 3.3.
-/

public section

noncomputable section

open Function Set Metric Topology CategoryTheory Limits
open scoped ContDiff Manifold

universe u

namespace TauCeti

section Attachment

variable {M : Type u} [TopologicalSpace M] {n : ℕ} {ι : Type u} {f : M → ℝ} {c ε : ℝ}

/-- The space `M_{c-ε} ∪_α ⨆ᵢ D^{k i}` obtained from the lower sublevel `M_{c-ε} = {f ≤ c - ε}`
by attaching one `k i`-disc along the attaching map
`OpenPartialHomeomorph.morseAttachingMap (φ i)` of each chart `φ i`, in which
`f = c - Σ_{j < k i} yⱼ² + Σ_{j ≥ k i} yⱼ²` and whose target contains the closed negative-coordinate
disc of radius `√ε`. It is the pushout in `TopCat` of the coproduct of the attaching maps and of the
boundary inclusions `∂D^{k i} → D^{k i}` (`TauCeti.isPushout_morseCellAttachment`). -/
def morseCellAttachment (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (k : ι → ℕ) (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2) :
    TopCat.{u} :=
  pushout (Sigma.desc fun i ↦ (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i))
    (Limits.Sigma.map fun i ↦ TopCat.diskBoundaryInclusion.{u} (k i))

/-- The inclusion of the lower sublevel `M_{c-ε}` into `TauCeti.morseCellAttachment`. -/
def morseCellAttachmentIncl (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (k : ι → ℕ) (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2) :
    TopCat.of {x | f x ≤ c - ε} ⟶ morseCellAttachment φ k hk hε hdisc hf :=
  pushout.inl _ _

/-- The characteristic map `D^{k i} → TauCeti.morseCellAttachment` of the cell attached along the
attaching map of the chart `φ i`. -/
def morseCellAttachmentCell (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (k : ι → ℕ) (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)
    (i : ι) : TopCat.disk.{u} (k i) ⟶ morseCellAttachment φ k hk hε hdisc hf :=
  Sigma.ι (fun i ↦ TopCat.disk.{u} (k i)) i ≫ pushout.inr _ _

variable (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
  (hk : ∀ i, k i ≤ n)
  (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
  (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)

/-- `TauCeti.morseCellAttachment` is the pushout of the coproduct of the attaching maps along the
coproduct of the boundary inclusions `∂D^{k i} → D^{k i}`, with the inclusion of the lower sublevel
and the characteristic maps of the cells as its legs. -/
theorem isPushout_morseCellAttachment (hε : 0 ≤ ε) :
    IsPushout (Sigma.desc fun i ↦ (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i))
      (Limits.Sigma.map fun i ↦ TopCat.diskBoundaryInclusion.{u} (k i))
      (morseCellAttachmentIncl φ k hk hε hdisc hf)
      (Sigma.desc (morseCellAttachmentCell φ k hk hε hdisc hf)) := by
  have h : Sigma.desc (morseCellAttachmentCell φ k hk hε hdisc hf) =
      (pushout.inr _ _ : _ ⟶ morseCellAttachment φ k hk hε hdisc hf) :=
    Sigma.hom_ext _ _ fun i ↦ by rw [Sigma.ι_comp_desc, morseCellAttachmentCell]
  rw [h]
  exact IsPushout.of_hasPushout _ _

/-- A map on the lower sublevel and maps on the discs which agree on the boundary spheres induce a
map out of `TauCeti.morseCellAttachment`. -/
def morseCellAttachmentDesc (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (k : ι → ℕ) (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)
    {Z : TopCat.{u}} (g : TopCat.of {x | f x ≤ c - ε} ⟶ Z)
    (G : ∀ i, TopCat.disk.{u} (k i) ⟶ Z)
    (h : ∀ i, (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) ≫ g =
      TopCat.diskBoundaryInclusion (k i) ≫ G i) :
    morseCellAttachment φ k hk hε hdisc hf ⟶ Z :=
  (isPushout_morseCellAttachment φ k hk hdisc hf hε).desc g (Sigma.desc G)
    (Sigma.hom_ext _ _ fun i ↦ by simpa using h i)

/-- The map out of `TauCeti.morseCellAttachment` restricts to the prescribed map on the lower
sublevel. -/
@[reassoc (attr := simp)]
theorem morseCellAttachmentIncl_desc (hε : 0 ≤ ε) {Z : TopCat.{u}}
    (g : TopCat.of {x | f x ≤ c - ε} ⟶ Z) (G : ∀ i, TopCat.disk.{u} (k i) ⟶ Z)
    (h : ∀ i, (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) ≫ g =
      TopCat.diskBoundaryInclusion (k i) ≫ G i) :
    morseCellAttachmentIncl φ k hk hε hdisc hf ≫
      morseCellAttachmentDesc φ k hk hε hdisc hf g G h = g :=
  IsPushout.inl_desc _ _ _ _

/-- The map out of `TauCeti.morseCellAttachment` restricts to the prescribed map on each disc. -/
@[reassoc (attr := simp)]
theorem morseCellAttachmentCell_desc (hε : 0 ≤ ε) {Z : TopCat.{u}}
    (g : TopCat.of {x | f x ≤ c - ε} ⟶ Z) (G : ∀ i, TopCat.disk.{u} (k i) ⟶ Z)
    (h : ∀ i, (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) ≫ g =
      TopCat.diskBoundaryInclusion (k i) ≫ G i) (i : ι) :
    morseCellAttachmentCell φ k hk hε hdisc hf i ≫
      morseCellAttachmentDesc φ k hk hε hdisc hf g G h = G i := by
  rw [morseCellAttachmentDesc, ← Sigma.ι_comp_desc (morseCellAttachmentCell φ k hk hε hdisc hf) i,
    Category.assoc, IsPushout.inr_desc, Sigma.ι_comp_desc]

/-- Every point of `TauCeti.morseCellAttachment` lies in the lower sublevel or in a cell. -/
theorem range_morseCellAttachmentIncl_union_iUnion_range_morseCellAttachmentCell (hε : 0 ≤ ε) :
    range (morseCellAttachmentIncl φ k hk hε hdisc hf) ∪
        ⋃ i, range (morseCellAttachmentCell φ k hk hε hdisc hf i) = univ := by
  simpa only [Sigma.ι_comp_desc] using
    TopCat.range_union_iUnion_range_of_isPushout_sigma
      (isPushout_morseCellAttachment φ k hk hdisc hf hε)

section ProdDesc

open unitInterval

variable (hε : 0 ≤ ε) {Y : Type u} [TopologicalSpace Y] (L : C(I × {x | f x ≤ c - ε}, Y))
  (C : ∀ i, C(I × TopCat.disk.{u} (k i), Y))
  (hC : ∀ i t s, C i (t, TopCat.diskBoundaryInclusion (k i) s) =
    L (t, (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) s))

end ProdDesc

section Iso

variable (φ₀ φ₁ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
  (hdisc₀ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₀ i).target)
  (hdisc₁ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₁ i).target)
  (hf₀ : ∀ i, ∀ y ∈ (φ₀ i).source,
    f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₀ i y j ^ 2)
  (hf₁ : ∀ i, ∀ y ∈ (φ₁ i).source,
    f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₁ i y j ^ 2)
  (h : ∀ i, TopCat.disk.{u} (k i) ≅ TopCat.disk.{u} (k i))
  (g : ∀ i, TopCat.diskBoundary.{u} (k i) ≅ TopCat.diskBoundary.{u} (k i))
  (hg : ∀ i, (g i).hom ≫ TopCat.diskBoundaryInclusion (k i) =
    TopCat.diskBoundaryInclusion (k i) ≫ (h i).hom)

end Iso

/-- The comparison map `M_{c-ε} ∪_α ⨆ᵢ D^{k i} → M_{c+ε}` from `TauCeti.morseCellAttachment` to
the sublevel `M_{c+ε} = {f ≤ c + ε}`, induced on the pushout by the inclusion of the lower sublevel
`M_{c-ε}` and by the characteristic maps `OpenPartialHomeomorph.morseCharacteristicMap` of the
cells. -/
def morseCellComparison (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (k : ι → ℕ) (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2) :
    morseCellAttachment φ k hk hε hdisc hf ⟶ TopCat.of {x | f x ≤ c + ε} :=
  morseCellAttachmentDesc φ k hk hε hdisc hf
    (TopCat.ofHom (sublevelInclusion f (c - ε) (c + ε) (by linarith)))
    (fun i ↦ (φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i)) fun i ↦
      OpenPartialHomeomorph.morseAttachingMap_comp_sublevelInclusion (hdisc i) (hf i) (hk i) hε

/-- On the lower sublevel, the comparison map is the inclusion `M_{c-ε} → M_{c+ε}`. -/
@[reassoc (attr := simp)]
theorem morseCellAttachmentIncl_comp_morseCellComparison (hε : 0 ≤ ε) :
    morseCellAttachmentIncl φ k hk hε hdisc hf ≫ morseCellComparison φ k hk hε hdisc hf =
      TopCat.ofHom (sublevelInclusion f (c - ε) (c + ε) (by linarith)) :=
  morseCellAttachmentIncl_desc _ _ _ _ _ _ _ _ _

/-- On the cell of the chart `φ i`, the comparison map is the characteristic map of the cell. -/
@[reassoc (attr := simp)]
theorem morseCellAttachmentCell_comp_morseCellComparison (hε : 0 ≤ ε) (i : ι) :
    morseCellAttachmentCell φ k hk hε hdisc hf i ≫ morseCellComparison φ k hk hε hdisc hf =
      (φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i) :=
  morseCellAttachmentCell_desc _ _ _ _ _ _ _ _ _ _

/-- The comparison map sends a point of the lower sublevel to itself. -/
theorem coe_morseCellComparison_morseCellAttachmentIncl (hε : 0 ≤ ε) (x : {x | f x ≤ c - ε}) :
    (morseCellComparison φ k hk hε hdisc hf (morseCellAttachmentIncl φ k hk hε hdisc hf x) : M) =
      x := by
  rw [← ConcreteCategory.comp_apply, morseCellAttachmentIncl_comp_morseCellComparison]
  exact coe_sublevelInclusion_apply f _ x

section Iso

variable (φ₀ φ₁ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
  (hdisc₀ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₀ i).target)
  (hdisc₁ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₁ i).target)
  (hf₀ : ∀ i, ∀ y ∈ (φ₀ i).source,
    f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₀ i y j ^ 2)
  (hf₁ : ∀ i, ∀ y ∈ (φ₁ i).source,
    f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₁ i y j ^ 2)
  (h : ∀ i, TopCat.disk.{u} (k i) ≅ TopCat.disk.{u} (k i))
  (g : ∀ i, TopCat.diskBoundary.{u} (k i) ≅ TopCat.diskBoundary.{u} (k i))
  (hg : ∀ i, (g i).hom ≫ TopCat.diskBoundaryInclusion (k i) =
    TopCat.diskBoundaryInclusion (k i) ≫ (h i).hom)

end Iso

/-- The image of the comparison map is the lower sublevel `M_{c-ε}` together with the cells
`{‖φ i x‖² ≤ ε, (φ i x)ⱼ = 0 for j ≥ k i}` of the charts. -/
theorem range_morseCellComparison (hε : 0 < ε) :
    range (morseCellComparison φ k hk hε.le hdisc hf) =
      {x : ↥{x | f x ≤ c + ε} | (x : M) ∈ {x | f x ≤ c - ε} ∪
        ⋃ i, (φ i).source ∩ φ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0}} := by
  refine Set.ext fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ | hy :=
      (range_morseCellAttachmentIncl_union_iUnion_range_morseCellAttachmentCell φ k hk hdisc hf
        hε.le).symm ▸ mem_univ y
    · refine Or.inl ?_
      rw [mem_ofPred_eq, coe_morseCellComparison_morseCellAttachmentIncl]
      exact x.property
    obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hy
    have hw : (φ i).morseCharacteristicMap (hk i) hε.le (hdisc i) (hf i) w ∈
        range ((φ i).morseCharacteristicMap (hk i) hε.le (hdisc i) (hf i)) := mem_range_self w
    rw [OpenPartialHomeomorph.range_morseCharacteristicMap (hdisc i) (hf i) (hk i) hε] at hw
    refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
    rwa [← ConcreteCategory.comp_apply, morseCellAttachmentCell_comp_morseCellComparison]
  · rintro (hx | hx)
    · exact ⟨morseCellAttachmentIncl φ k hk hε.le hdisc hf ⟨x, hx⟩,
        Subtype.ext (coe_morseCellComparison_morseCellAttachmentIncl φ k hk hdisc hf hε.le _)⟩
    obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    have hx' : x ∈ range ((φ i).morseCharacteristicMap (hk i) hε.le (hdisc i) (hf i)) := by
      rw [OpenPartialHomeomorph.range_morseCharacteristicMap (hdisc i) (hf i) (hk i) hε]
      exact hx
    obtain ⟨w, rfl⟩ := hx'
    exact ⟨morseCellAttachmentCell φ k hk hε.le hdisc hf i w, by
      rw [← ConcreteCategory.comp_apply, morseCellAttachmentCell_comp_morseCellComparison]⟩

/-- On the cells, the comparison map restricts to the characteristic maps. -/
private theorem ι_comp_morseCellComparison (hε : 0 ≤ ε) (i : ι) :
    Sigma.ι (fun i ↦ TopCat.disk.{u} (k i)) i ≫
        Sigma.desc (morseCellAttachmentCell φ k hk hε hdisc hf) ≫
          morseCellComparison φ k hk hε hdisc hf =
      (φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i) := by
  rw [← Category.assoc, Sigma.ι_comp_desc, morseCellAttachmentCell_comp_morseCellComparison]

/-- **The handle-to-cell comparison is a closed embedding.** For a continuous `f` on a Hausdorff
space, the comparison map `M_{c-ε} ∪_α ⨆ᵢ D^{k i} → M_{c+ε}` of finitely many normal-form charts
with disjoint sources is a closed embedding. -/
theorem isClosedEmbedding_morseCellComparison [T2Space M] [Finite ι] (hfc : Continuous f)
    (hφ : Pairwise (Disjoint on fun i ↦ (φ i).source)) (hε : 0 < ε) :
    IsClosedEmbedding (morseCellComparison φ k hk hε.le hdisc hf) :=
  TopCat.isClosedEmbedding_of_isPushout_sigma_of_comp
    (isClosedEmbedding_sublevelInclusion hfc (by linarith))
    (fun i ↦ (φ i).isClosedEmbedding_morseCharacteristicMap (hdisc i) (hf i) (hk i) hε)
    (fun i i' h ↦ (Set.disjoint_iff.1 ((φ i).disjoint_range_morseCharacteristicMap (hdisc i)
      (hf i) (hφ h) (hdisc i') (hf i') (hk i) (hk i') hε.le)).trans (empty_subset _))
    (fun i ↦ (φ i).mem_range_diskBoundaryInclusion_of_morseCharacteristicMap (hdisc i) (hf i)
      (hk i) hε)
    (isPushout_morseCellAttachment φ k hk hdisc hf hε.le)
    (morseCellAttachmentIncl_comp_morseCellComparison φ k hk hdisc hf hε.le)
    (ι_comp_morseCellComparison φ k hk hdisc hf hε.le)

end Attachment

section Deformation

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {n : ℕ} {ι : Type u} {f : M → ℝ} {c ε : ℝ}

/-- **The handle-to-cell comparison is a homotopy equivalence relative to the lower sublevel.**
Let `f` be smooth and let `ψ i` be finitely many charts with pairwise disjoint sources, whose
targets contain the closed ball of radius `√(2ε)` about `0`, in which
`f = c - Σ_{j < k i} yⱼ² + Σ_{j ≥ k i} yⱼ²`. If the band `f⁻¹[c - ε, c + ε]` is compact and its
critical points lie in the charts, then the comparison map
`Φ : M_{c-ε} ∪_α ⨆ᵢ D^{k i} → M_{c+ε}` has a left inverse `g` such that `Φ ∘ g` is homotopic to
the identity of `M_{c+ε}` relative to the image of `Φ`, which contains the lower sublevel
`M_{c-ε}`. -/
theorem exists_morseCellAttachment_deformation [Finite ι] (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source)) (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
    (hε : 0 < ε)
    (hball : ∀ i, closedBall 0 √(2 * ε) ⊆ (ψ i).target)
    (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ i).source) :
    ∃ g : C({x | f x ≤ c + ε}, morseCellAttachment (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk
        hε.le
        (fun i ↦ closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball i)) hf),
      LeftInverse g (morseCellComparison (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le
        (fun i ↦ closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball i))
        hf) ∧
      (ContinuousMap.id _).HomotopicRel
        ((morseCellComparison (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le
          (fun i ↦ closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball i))
          hf).hom.comp g)
        (range (morseCellComparison (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le
          (fun i ↦ closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball i))
          hf)) := by
  have hdisc' (i : ι) :
      closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ i).target :=
    closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball i)
  set φ := fun i ↦ (ψ i).toOpenPartialHomeomorph
  set Φ := morseCellComparison φ k hk hε.le hdisc' hf
  obtain ⟨r, hr, ⟨G⟩⟩ :=
    exists_sublevel_union_cells_deformation hfs ψ hψ k hball hf hcompact hcrit
  have hΦ := isClosedEmbedding_morseCellComparison φ k hk hdisc' hf hfs.continuous hψ hε
  have hrange := range_morseCellComparison φ k hk hdisc' hf hε
  -- The retraction `r` lands in the image of `Φ`, which `Φ` identifies with the attachment.
  let j : C(↥({x | f x ≤ c + ε} ∩ ({x | f x ≤ c - ε} ∪
      ⋃ i, (φ i).source ∩ φ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0})),
      range Φ) :=
    ⟨fun x ↦ ⟨⟨x, x.property.1⟩, hrange ▸ x.property.2⟩,
      ((continuous_subtypeVal.subtype_mk _).subtype_mk _)⟩
  refine ⟨hΦ.isEmbedding.toHomeomorph.symm.toContinuousMap.comp (j.comp r), fun y ↦ ?_, ?_⟩
  · have hy : (Φ y : M) ∈ {x | f x ≤ c - ε} ∪
        ⋃ i, (φ i).source ∩ φ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0} := by
      have := mem_range_self (f := Φ) y
      rwa [hrange] at this
    have hry : r (Φ y) = ⟨Φ y, (Φ y).property, hy⟩ := hr ⟨Φ y, (Φ y).property, hy⟩
    have hjr : j (r (Φ y)) = ⟨Φ y, mem_range_self y⟩ := by
      rw [hry]
      rfl
    exact (congrArg hΦ.isEmbedding.toHomeomorph.symm hjr).trans
      (hΦ.isEmbedding.toHomeomorph_symm_apply y)
  · have hcomp : Φ.hom.comp (hΦ.isEmbedding.toHomeomorph.symm.toContinuousMap.comp (j.comp r)) =
        (ContinuousMap.inclusion inter_subset_left).comp r := by
      ext x
      have h := congrArg Subtype.val (hΦ.isEmbedding.toHomeomorph.apply_symm_apply (j (r x)))
      rw [IsEmbedding.toHomeomorph_apply_coe] at h
      exact congrArg Subtype.val h
    rw [hcomp, hrange]
    exact ⟨G.symm⟩

/-- **Milnor's cell attachment theorem, in pushout form.** Let `f` be a Morse function and `c` a
value with a compact band `f⁻¹[c - δ, c + δ]`. Then for some `0 < ε ≤ δ` there are normalized Morse
charts `ψ p` at the critical points `p` on the level `c`, with pairwise disjoint sources, such that
the comparison map `Φ : M_{c-ε} ∪_α ⨆ₚ D^{λ p} → M_{c+ε}` from the lower sublevel with one cell of
dimension the Morse index `λ p` attached at each `p` has a left inverse `g`, and `Φ ∘ g` is
homotopic to the identity of `M_{c+ε}` relative to the image of `Φ`, which contains the lower
sublevel `M_{c-ε}`. -/
theorem IsMorse.exists_morseCellAttachment_deformation (hf : IsMorse I f) {δ : ℝ} (hδ : 0 < δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, ∃ hε : 0 < ε, ε ≤ δ ∧
      ∃ ψ : ↥(criticalPoints I f ∩ f ⁻¹' {c}) →
          PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
        Pairwise (Disjoint on fun p ↦ (ψ p).source) ∧ (∀ p, ↑p ∈ (ψ p).source ∧ ψ p p = 0) ∧
        ∃ (hball : ∀ p, closedBall 0 √ε ⊆ (ψ p).target)
          (hψ : ∀ p, ∀ y ∈ (ψ p).source,
            f y = c + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ p y i ^ 2),
          ∃ g : C({x | f x ≤ c + ε}, morseCellAttachment (fun p ↦ (ψ p).toOpenPartialHomeomorph)
              (manifoldMorseIndex I f ·) (fun _ ↦ manifoldMorseIndex_le_finrank) hε.le
              (fun p ↦ inter_subset_left.trans (hball p)) hψ),
            LeftInverse g (morseCellComparison (fun p ↦ (ψ p).toOpenPartialHomeomorph)
              (manifoldMorseIndex I f ·) (fun _ ↦ manifoldMorseIndex_le_finrank) hε.le
              (fun p ↦ inter_subset_left.trans (hball p)) hψ) ∧
            (ContinuousMap.id _).HomotopicRel
              ((morseCellComparison (fun p ↦ (ψ p).toOpenPartialHomeomorph)
                (manifoldMorseIndex I f ·) (fun _ ↦ manifoldMorseIndex_le_finrank) hε.le
                (fun p ↦ inter_subset_left.trans (hball p)) hψ).hom.comp g)
              (range (morseCellComparison (fun p ↦ (ψ p).toOpenPartialHomeomorph)
                (manifoldMorseIndex I f ·) (fun _ ↦ manifoldMorseIndex_le_finrank) hε.le
                (fun p ↦ inter_subset_left.trans (hball p)) hψ)) := by
  obtain ⟨_, ε, hε, hεδ, ψ, hψ, hψ₀, hball, hψf, hband, hcrit⟩ :=
    hf.exists_morseCharts_of_isCompact hδ hcompact
  exact ⟨ε, hε, hεδ, ψ, hψ, hψ₀,
    fun p ↦ (hball p).trans' (closedBall_subset_closedBall (Real.sqrt_le_sqrt_two_mul ε)), _,
    TauCeti.exists_morseCellAttachment_deformation hf.contMDiff ψ hψ _
      (fun _ ↦ manifoldMorseIndex_le_finrank) hε hball hψf hband hcrit⟩

end Deformation

end TauCeti
