/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/DeformationRetract.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Topology.Homeomorph.Extend
import TauCeti.Topology.OpenPartialHomeomorph.Basic

/-!
# Deformation retractions

Two successive strong deformation retractions compose: first deform onto the intermediate
space, then run its deformation after the first retraction. The resulting homotopy fixes
the image of the final inclusion throughout. Inclusions are expressed as continuous maps,
so the result also applies to subspaces represented by different but homeomorphic types; for
subsets of one space, `ContinuousMap.HomotopicRel.exists_inter_deformation_trans` states it with
set inclusions.
A strong deformation retraction also determines every retraction onto the same subspace up to
homotopy relative to that subspace (`ContinuousMap.HomotopicRel.of_leftInverse`).
Strong deformation retractions of subsets also transport along homeomorphisms
(`Homeomorph.exists_deformation_of_image_eq`).

A homotopy from the identity, relative to `K`, that maps a set `S` into itself at all times
restricts to a homotopy from the identity of `S` relative to the points of `S` in `K`
(`ContinuousMap.HomotopyRel.restrictInvariant`), ending at the restricted end map
(`ContinuousMap.HomotopyRel.restrictInvariantEnd`). In particular, a contraction of the points
satisfying a predicate `P` onto a point `x₀`, relative to `{x₀}`, restricts to a contraction of the
points satisfying any stronger predicate `Q` that it preserves
(`ContinuousMap.HomotopyRel.restrictSubtype`).

A homotopy from the identity that fixes a subset `S` at all times and ends in `S` gives a strong
deformation retraction onto `S` (`TauCeti.exists_strong_deformation_retraction_of_homotopy`).

Strong deformation retractions of model spaces glue along open partial homeomorphisms with
disjoint sources. If `φ i : M → Y i` have pairwise disjoint sources and `G i` deforms `Y i` onto
`Q i`, reading `G i` in the chart `φ i` and extending by the identity gives a deformation of a set
`X ⊆ M`, provided the points of `X` that the model deformations move stay in `X` and in compact
subsets of the chart targets. It retracts `X` onto the points of `X` whose image in every chart
containing them lies in `Q i` (`TauCeti.exists_inter_deformation_of_charts`). This is how Milnor's
handle retraction in a quadratic model is carried to a manifold, both in Morse charts and in
tubular neighbourhoods of Morse–Bott critical submanifolds.

A deformation retraction — a map `i : Y → Z` with a continuous left inverse `r : Z → Y` such that
`i ∘ r` is homotopic to the identity — exhibits `i` as a homotopy equivalence `Y ≃ₕ Z`
(`ContinuousMap.HomotopyEquiv.ofDeformationRetraction`). More generally, a deformation retraction in
the weak sense of `B` onto `A ⊆ B` is a deformation of `B` within itself, starting at the identity,
ending inside `A`, and keeping `A` inside `A` at all times; the inclusion of `A` is then a homotopy
equivalence (`ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction`). Unlike a strong
deformation retraction, the deformation need not fix `A`, which allows straight-line deformations
that slide points of `A` within `A`.

Deformations of an open piece extend by the identity. Let `j : Y → X` be an open embedding. A
continuous family of self-maps of `Y` which fixes the points of `j ⁻¹' V`, for an open
neighbourhood `V` of the complement of the range of `j`, extends by the identity to a continuous
family of self-maps of `X` (`Topology.IsOpenEmbedding.exists_continuousMap_extend_id`). Hence a
strong deformation retraction of `j ⁻¹' S` onto `j ⁻¹' T` extends to one of `S` onto `T`,
provided the points of `S` outside the range of `j` have an open neighbourhood `V` with
`S ∩ V ⊆ T` (`Topology.IsOpenEmbedding.exists_deformation_of_preimage`). This is how deformations
of the smooth part `X \ A` of a space, built for instance from the flow of a function `F` that is
small near the closed set `A`, are turned into deformations of `X` fixing `A`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0, Exercise 4
  (deformation retractions in the weak sense).
-/

public section

open Set Function

namespace ContinuousMap.HomotopicRel

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Compose the relative homotopies of two strong deformation retractions. The first
retraction must be a left inverse of its inclusion; no separation or closedness is needed. -/
theorem comp_retractions {i : C(Y, X)} {j : C(Z, Y)} {r : C(X, Y)} {s : C(Y, Z)}
    (hX : (ContinuousMap.id X).HomotopicRel (i.comp r) (range i))
    (hY : (ContinuousMap.id Y).HomotopicRel (j.comp s) (range j))
    (hr : LeftInverse r i) :
    (ContinuousMap.id X).HomotopicRel ((i.comp j).comp (s.comp r)) (range (i.comp j)) := by
  obtain ⟨H⟩ := hX
  obtain ⟨G⟩ := hY
  let H' : (ContinuousMap.id X).HomotopyRel (i.comp r) (range (i.comp j)) :=
    { H with prop' := fun t x hx => H.eq_fst t (by
        obtain ⟨z, rfl⟩ := hx
        exact mem_range_self (j z)) }
  let G' : (i.comp r).HomotopyRel ((i.comp j).comp (s.comp r))
      (range (i.comp j)) :=
    { toFun := fun p => i (G (p.1, r p.2))
      continuous_toFun := i.continuous.comp
        (G.continuous.comp (continuous_fst.prodMk (r.continuous.comp continuous_snd)))
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp
      prop' := by
        rintro t x ⟨z, rfl⟩
        simpa only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, hr (j z),
          ContinuousMap.id_apply] using congrArg i (G.eq_fst t (mem_range_self z)) }
  exact ⟨H'.trans G'⟩

/-- **Retractions onto a strong deformation retract are unique up to relative homotopy.** If the
composite of `r'` with `i` is homotopic to the identity relative to `S`, then every left inverse
`r` of `i` is homotopic to `r'` relative to `S`. No condition relating `S` to the range of `i` is
needed. -/
theorem of_leftInverse {i : C(Y, X)} {r r' : C(X, Y)} {S : Set X}
    (h : (i.comp r').HomotopicRel (ContinuousMap.id X) S) (hr : LeftInverse r i) :
    r'.HomotopicRel r S := by
  -- Apply `r` to the homotopy from `i ∘ r'` to the identity; `r ∘ i ∘ r' = r'`.
  have hri : r.comp i = ContinuousMap.id Y := ContinuousMap.ext hr
  simpa only [← ContinuousMap.comp_assoc, hri, ContinuousMap.id_comp, ContinuousMap.comp_id] using
    h.comp_continuousMap r

variable {A B S : Set X} in
/-- **Strong deformation retractions of subspaces compose.** Let `B ⊆ A` be subspaces, and let
`S` be a set with `A ∩ S ⊆ B`. If `B` is a strong deformation retract of `A`, and `B ∩ S` is
one of `B`, then `A ∩ S` is a strong deformation retract of `A`. -/
theorem exists_inter_deformation_trans (hBA : B ⊆ A) (hSB : A ∩ S ⊆ B)
    (h₁ : ∃ r : C(A, B), (∀ b, r (ContinuousMap.inclusion hBA b) = b) ∧
      Nonempty (((ContinuousMap.inclusion hBA).comp r).HomotopyRel (.id A) {x | (x : X) ∈ B}))
    (h₂ : ∃ r : C(B, ↥(B ∩ S)), (∀ b, r (ContinuousMap.inclusion inter_subset_left b) = b) ∧
      Nonempty (((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel (.id B)
        {x | (x : X) ∈ S})) :
    ∃ r : C(A, ↥(A ∩ S)), (∀ a, r (ContinuousMap.inclusion inter_subset_left a) = a) ∧
      Nonempty (((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel (.id A)
        {x | (x : X) ∈ S}) := by
  obtain ⟨r₁, hr₁, ⟨H₁⟩⟩ := h₁
  obtain ⟨r₂, -, ⟨H₂⟩⟩ := h₂
  have e₁ : range (ContinuousMap.inclusion hBA) = {x : A | (x : X) ∈ B} := range_inclusion hBA
  have e₂ : range (ContinuousMap.inclusion (inter_subset_left : B ∩ S ⊆ B)) =
      {x : B | (x : X) ∈ S} :=
    Set.ext fun x ↦ ⟨by rintro ⟨y, rfl⟩; exact y.property.2, fun hx ↦ ⟨⟨x, x.property, hx⟩, rfl⟩⟩
  obtain ⟨H⟩ := comp_retractions (e₁ ▸ ⟨H₁.symm⟩) (by rw [e₂]; exact ⟨H₂.symm⟩) hr₁
  have e : range ((ContinuousMap.inclusion hBA).comp
      (ContinuousMap.inclusion (inter_subset_left : B ∩ S ⊆ B))) = {x : A | (x : X) ∈ S} :=
    Set.ext fun x ↦
        ⟨by rintro ⟨y, rfl⟩; exact y.property.2, fun hx ↦ ⟨⟨x, hSB ⟨x.property, hx⟩, hx⟩, rfl⟩⟩
  rw [e] at H
  -- The retraction fixes `A ∩ S`, since the homotopy does.
  exact ⟨(ContinuousMap.inclusion (inter_subset_inter_left S hBA)).comp (r₂.comp r₁),
    fun a ↦ Subtype.ext congr(Subtype.val $(H.symm.fst_eq_snd (x := ⟨a,
        a.property.1⟩) a.property.2)),
    ⟨H.symm⟩⟩

end ContinuousMap.HomotopicRel

namespace ContinuousMap.HomotopyRel

variable {X : Type*} [TopologicalSpace X] {g : C(X, X)} {K S : Set X}

variable {P Q : X → Prop}

end ContinuousMap.HomotopyRel

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

end Homeomorph

namespace ContinuousMap.HomotopyEquiv

open scoped unitInterval

/-- **A deformation retraction gives a homotopy equivalence.** If `r : C(Z, Y)` is a left inverse
of `i : C(Y, Z)` and `i ∘ r` is homotopic to the identity of `Z`, then `i` is a homotopy
equivalence `Y ≃ₕ Z` with homotopy inverse `r`. For `A ⊆ B`, taking for `i` the inclusion
`ContinuousMap.inclusion` shows that the inclusion of a strong deformation retract is a homotopy
equivalence. -/
def ofDeformationRetraction {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y, Z)) (r : C(Z, Y)) (hri : LeftInverse r i)
    (hir : (i.comp r).Homotopic (ContinuousMap.id Z)) : Y ≃ₕ Z where
  toFun := i
  invFun := r
  left_inv :=
    have h : r.comp i = ContinuousMap.id Y := ContinuousMap.ext hri
    h ▸ ContinuousMap.Homotopic.refl _
  right_inv := hir

/-- The forward continuous map of `ContinuousMap.HomotopyEquiv.ofDeformationRetraction` is `i`. -/
@[simp]
theorem ofDeformationRetraction_toFun {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y, Z)) (r : C(Z, Y)) (hri : LeftInverse r i)
    (hir : (i.comp r).Homotopic (ContinuousMap.id Z)) :
    (ofDeformationRetraction i r hri hir).toFun = i :=
  (rfl)

/-- The homotopy inverse of `ContinuousMap.HomotopyEquiv.ofDeformationRetraction` acts on points
as `r`. -/
@[simp]
theorem ofDeformationRetraction_symm_apply {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y, Z)) (r : C(Z, Y)) (hri : LeftInverse r i)
    (hir : (i.comp r).Homotopic (ContinuousMap.id Z)) (z : Z) :
    (ofDeformationRetraction i r hri hir).symm z = r z :=
  (rfl)

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

end ContinuousMap.HomotopyEquiv

namespace Topology.IsOpenEmbedding

open unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {j : Y → X}

end Topology.IsOpenEmbedding

namespace TauCeti

section ChartGluing

open unitInterval

variable {M ι : Type*} [TopologicalSpace M] {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
  {φ : ∀ i, OpenPartialHomeomorph M (Y i)} {r : ∀ i, C(Y i, Y i)} {Q : ∀ i, Set (Y i)}
  {G : ∀ i, (r i).HomotopyRel (ContinuousMap.id (Y i)) (Q i)} {t : I} {x : M} {i : ι}

/-- The deformations `G i` read in the charts `φ i`, and extended by the identity outside their
sources. -/
private noncomputable def chartDeformation (φ : ∀ i, OpenPartialHomeomorph M (Y i))
    (G : ∀ i, (r i).HomotopyRel (ContinuousMap.id (Y i)) (Q i)) (t : I) (x : M) : M := by
  classical
  exact if h : ∃ i, x ∈ (φ i).source then (φ h.choose).symm (G h.choose (t, φ h.choose x)) else x

private theorem chartDeformation_of_mem (hφ : Pairwise (Disjoint on fun i ↦ (φ i).source))
    (hx : x ∈ (φ i).source) : chartDeformation φ G t x = (φ i).symm (G i (t, φ i x)) := by
  have h : ∃ j, x ∈ (φ j).source := ⟨i, hx⟩
  have hi : h.choose = i := hφ.eq (not_disjoint_iff.2 ⟨x, h.choose_spec, hx⟩)
  rw [chartDeformation, dite_eq_left h]
  generalize h.choose = j at hi ⊢
  subst hi
  rfl

private theorem chartDeformation_of_forall_notMem (hx : ∀ i, x ∉ (φ i).source) :
    chartDeformation φ G t x = x := by
  rw [chartDeformation, dite_eq_right (not_exists.2 hx)]

section Hypotheses

variable {C : ∀ i, Set (Y i)} {X : Set M}
  (hφ : Pairwise (Disjoint on fun i ↦ (φ i).source)) (hCφ : ∀ i, C i ⊆ (φ i).target)
  (hX : ∀ i, ∀ x ∈ X ∩ (φ i).source, φ i x ∉ Q i →
    ∀ t, G i (t, φ i x) ∈ C i ∧ (φ i).symm (G i (t, φ i x)) ∈ X)
include hX

include hCφ in
/-- In a chart, the model deformation of a point of `X` stays in the chart target, and returns to
`X`. -/
private theorem deformation_mem_target_and_mem (hxX : x ∈ X) (hx : x ∈ (φ i).source) (t : I) :
    G i (t, φ i x) ∈ (φ i).target ∧ (φ i).symm (G i (t, φ i x)) ∈ X := by
  by_cases hQ : φ i x ∈ Q i
  · rw [(G i).eq_snd t hQ, ContinuousMap.id_apply, (φ i).left_inv hx]
    exact ⟨(φ i).map_source hx, hxX⟩
  · obtain ⟨hC, hmem⟩ := hX i x ⟨hxX, hx⟩ hQ t
    exact ⟨hCφ i hC, hmem⟩

include hφ hCφ in
private theorem chartDeformation_mem (hx : x ∈ X) (t : I) : chartDeformation φ G t x ∈ X := by
  by_cases h : ∃ i, x ∈ (φ i).source
  · obtain ⟨i, hi⟩ := h
    rw [chartDeformation_of_mem hφ hi]
    exact (deformation_mem_target_and_mem hCφ hX hx hi t).2
  · rwa [chartDeformation_of_forall_notMem (not_exists.1 h)]

include hφ in
/-- A point of `X` in a chart whose image lies outside `C i` is not moved. -/
private theorem chartDeformation_eq_self_of_notMem (hxX : x ∈ X) (hx : x ∈ (φ i).source)
    (hxC : φ i x ∉ C i) (t : I) : chartDeformation φ G t x = x := by
  have hQ : φ i x ∈ Q i := by
    by_contra hQ
    exact hxC (by simpa using (hX i x ⟨hxX, hx⟩ hQ 1).1)
  rw [chartDeformation_of_mem hφ hx, (G i).eq_snd t hQ, ContinuousMap.id_apply, (φ i).left_inv hx]

include hφ hCφ in
/-- The glued deformation is continuous on `X`: near a point of a chart source it is the model
deformation read in that chart, and away from the compact sets `(φ i).symm '' C i` it is the
identity. -/
private theorem continuous_chartDeformation [T2Space M] [Finite ι] (hC : ∀ i, IsCompact (C i)) :
    Continuous fun p : I × X ↦ chartDeformation φ G p.1 p.2 := by
  have hval : Continuous fun q : I × X ↦ (q.2 : M) := continuous_subtypeVal.comp continuous_snd
  set K := ⋃ i, (φ i).symm '' C i
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i ↦
    (φ i).isClosed_image_symm_of_isCompact (hC i) (hCφ i)
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases h : ∃ i, (p.2 : M) ∈ (φ i).source
  · obtain ⟨i, hi⟩ := h
    have hU : IsOpen {q : I × X | (q.2 : M) ∈ (φ i).source} := (φ i).open_source.preimage hval
    have hcU : ContinuousOn (fun q : I × X ↦ (φ i).symm (G i (q.1, φ i q.2)))
        {q : I × X | (q.2 : M) ∈ (φ i).source} :=
      (φ i).continuousOn_symm.comp ((G i).continuous.comp_continuousOn
        (continuousOn_fst.prodMk ((φ i).continuousOn.comp hval.continuousOn fun _ hq ↦ hq)))
        fun q hq ↦ (deformation_mem_target_and_mem hCφ hX q.2.property hq q.1).1
    exact (hcU.continuousAt (hU.mem_nhds hi)).congr
      (Filter.eventually_of_mem (hU.mem_nhds hi) fun q hq ↦ (chartDeformation_of_mem hφ hq).symm)
  · have hpK : (p.2 : M) ∉ K := by
      simp only [K, mem_iUnion, not_exists]
      rintro i ⟨z, hz, hzp⟩
      exact not_exists.1 h i (hzp ▸ (φ i).map_target (hCφ i hz))
    refine hval.continuousAt.congr (Filter.eventually_of_mem
      ((hK.isOpen_compl.preimage hval).mem_nhds hpK) fun q hq ↦ ?_)
    by_cases hq' : ∃ i, (q.2 : M) ∈ (φ i).source
    · obtain ⟨i, hi⟩ := hq'
      refine (chartDeformation_eq_self_of_notMem hφ hX q.2.property hi
        (fun hqC ↦ hq (mem_iUnion.2 ⟨i, φ i q.2, hqC, ?_⟩)) q.1).symm
      exact (φ i).left_inv hi
    · exact (chartDeformation_of_forall_notMem (not_exists.1 hq')).symm

include hφ hCφ in
/-- **Strong deformation retractions glue along charts with disjoint sources.** Let `φ i` be open
partial homeomorphisms of `M` with pairwise disjoint sources, and let `G i` be a homotopy from a
retraction `r i` of `Y i` onto `Q i` to the identity which fixes `Q i`. Let `X ⊆ M` be a set
whose points `x` in a chart with `φ i x ∉ Q i` are moved by `G i` only within a compact set
`C i` inside the chart target, and back into `X`. Then `X ∩ S` is a strong deformation retract of
`X`, where `S` consists, among the points of `X`, of those whose image in every chart containing
them lies in `Q i`: the deformation is `G i` read in the chart `φ i`, and the identity outside the
chart sources. -/
theorem exists_inter_deformation_of_charts [T2Space M] [Finite ι] (hC : ∀ i, IsCompact (C i))
    (hr : ∀ i y, r i y ∈ Q i) {S : Set M}
    (hS : ∀ x ∈ X, x ∈ S ↔ ∀ i, x ∈ (φ i).source → φ i x ∈ Q i) :
    ∃ r : C(X, ↥(X ∩ S)),
      (∀ x, r (ContinuousMap.inclusion inter_subset_left x) = x) ∧
      Nonempty (((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel
        (ContinuousMap.id X) {x | (x : M) ∈ S}) := by
  -- Points of `S` are not moved, at any time.
  have hfixS {x : M} (hxX : x ∈ X) (hxS : x ∈ S) (t : I) : chartDeformation φ G t x = x := by
    by_cases h : ∃ i, x ∈ (φ i).source
    · obtain ⟨i, hi⟩ := h
      rw [chartDeformation_of_mem hφ hi, (G i).eq_snd t ((hS x hxX).1 hxS i hi),
        ContinuousMap.id_apply, (φ i).left_inv hi]
    · exact chartDeformation_of_forall_notMem (not_exists.1 h)
  -- At time `1` the deformation is the identity.
  have hG1 (x : M) : chartDeformation φ G 1 x = x := by
    by_cases h : ∃ i, x ∈ (φ i).source
    · obtain ⟨i, hi⟩ := h
      rw [chartDeformation_of_mem hφ hi, (G i).apply_one, ContinuousMap.id_apply,
        (φ i).left_inv hi]
    · exact chartDeformation_of_forall_notMem (not_exists.1 h)
  -- At time `0` it lands in `S`, since the model retractions land in the model sets.
  have hG0S {x : M} (hxX : x ∈ X) : chartDeformation φ G 0 x ∈ S := by
    refine (hS _ (chartDeformation_mem hφ hCφ hX hxX 0)).2 fun j hj ↦ ?_
    by_cases h : ∃ i, x ∈ (φ i).source
    · obtain ⟨i, hi⟩ := h
      have hmem := (deformation_mem_target_and_mem hCφ hX hxX hi 0).1
      rw [chartDeformation_of_mem hφ hi] at hj ⊢
      obtain rfl : j = i := hφ.eq (not_disjoint_iff.2 ⟨_, hj, (φ i).map_target hmem⟩)
      rw [(φ j).right_inv hmem, (G j).apply_zero]
      exact hr j _
    · rw [chartDeformation_of_forall_notMem (not_exists.1 h)] at hj
      exact absurd hj (not_exists.1 h j)
  have hcont := continuous_chartDeformation hφ hCφ hX hC
  refine ⟨⟨fun x ↦ ⟨chartDeformation φ G 0 x, chartDeformation_mem hφ hCφ hX x.property 0,
      hG0S x.property⟩,
      (hcont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    fun x ↦ Subtype.ext (hfixS x.property.1 x.property.2 0), ⟨?_⟩⟩
  exact
    { toFun p := ⟨chartDeformation φ G p.1 p.2, chartDeformation_mem hφ hCφ hX p.2.property p.1⟩
      continuous_toFun := hcont.subtype_mk _
      map_zero_left x := rfl
      map_one_left x := Subtype.ext (hG1 x)
      prop' t x hx := Subtype.ext ((hfixS x.property hx t).trans (hfixS x.property hx 0).symm) }

end Hypotheses

end ChartGluing

end TauCeti
