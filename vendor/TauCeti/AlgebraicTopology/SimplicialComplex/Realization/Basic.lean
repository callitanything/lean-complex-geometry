/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/SimplicialComplex/Realization/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Geometric realization of an abstract simplicial complex

This file realizes an abstract simplicial complex in the real vector space of finitely supported
functions on its vertices. A vertex `v` is represented by the coordinate vector
`Finsupp.single v 1`; the realization is the union of the convex hulls of the images of the faces.
Thus points of the realization are precisely finite barycentric combinations supported on a face.

The construction uses `Geometry.SimplicialComplex.onFinsupp` from Mathlib, which proves that the
standard coordinate vectors are affinely independent and that their convex hulls intersect along
common faces. The polyhedron carries the weak topology: the final topology for the inclusions of
all its closed simplices. This avoids a finiteness or local-finiteness hypothesis on `K`.

The resulting space is the polyhedron `|K|` of the abstract simplicial complex `K`. It is the
space used in the definition of a triangulation (`TauCeti.IsTriangulable`).

## Main definitions

* `AbstractSimplicialComplex.standardGeometricComplex`: the standard geometric complex of `K`.
* `AbstractSimplicialComplex.Realization`: the topological space underlying its polyhedron.
* `AbstractSimplicialComplex.faceBarycenter`: the barycenter of a face in standard coordinates.
* `AbstractSimplicialComplex.RealizationCell.barycenter`: the barycentre of a cell, as a point of
  the realization.

## Main results

* `mem_standardGeometricComplex_faces_iff`: the geometric faces are exactly the coordinate images
  of the abstract faces.
* `mem_realization_iff`: a finitely supported function belongs to the polyhedron exactly when it
  lies in the convex hull of the coordinate image of some abstract face.
* `faceBarycenter_mem`: a face barycenter belongs to its closed simplex.
* `Finset.range_linearCombination_standardSimplex`: the combinations of a family with weights in
  a closed coordinate simplex form its convex hull.
* `mem_range_faceInclusion_carrier`, `iUnion_range_faceInclusion`: closed faces cover the
  realization, with each point in the face of its carrier.
* `isClosedEmbedding_faceInclusion`: every closed simplex is closed embedded in the realization.
* `isQuotientMap_sigma_faceInclusion`: the closed faces present the realization as a quotient.
  By Mathlib's `compactlyGeneratedSpace_of_coinduced`, the realization is compactly generated.
* `isClosedMap_of_locallyFinite_faceInclusion`: a continuous map into a Hausdorff space is closed
  when the images of the closed simplices form a locally finite family.
* `vertex`: the canonical point of the realization corresponding to a vertex.
* `realizationBotHomeomorph`: the realization of the bottom complex is its discrete vertex space.
* `RealizationCell.sum_apply_vertexEmbedding_eq_one`: the coordinates of a point of the closed
  simplex of a cell sum to one over the vertices of the cell.
-/

public section

noncomputable section

open Set TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*}

attribute [local instance] Classical.decEq

/-- The standard geometric simplicial complex associated to an abstract simplicial complex.

Each vertex is sent to its coordinate vector in `ι →₀ ℝ`. This is Mathlib's
`Geometry.SimplicialComplex.onFinsupp` construction. -/
noncomputable def standardGeometricComplex (K : AbstractSimplicialComplex ι) :
    Geometry.SimplicialComplex ℝ (ι →₀ ℝ) :=
  Geometry.SimplicialComplex.onFinsupp K.toPreAbstractSimplicialComplex

/-- The carrier of the geometric realization (polyhedron) of an abstract simplicial complex. -/
noncomputable abbrev Realization (K : AbstractSimplicialComplex ι) : Type _ :=
  (standardGeometricComplex K).space

/-- The closed simplex spanned by a finite vertex set, in standard barycentric coordinates. -/
noncomputable abbrev StandardSimplex (σ : Finset ι) : Type _ :=
  convexHull ℝ (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ))

/-- The topology induced by the coordinatewise topology on `ι → ℝ`. These are the domain
topologies used to define the weak topology on the whole realization. -/
instance (σ : Finset ι) : TopologicalSpace (StandardSimplex σ) :=
  TopologicalSpace.induced (fun x : StandardSimplex σ => (x.val : ι → ℝ)) inferInstance

/-- Every closed coordinate simplex is compact, even in an infinite vertex set. -/
instance instCompactSpaceStandardSimplex (σ : Finset ι) : CompactSpace (StandardSimplex σ) := by
  let c := Finsupp.lcoeFun (R := ℝ) (α := ι) (M := ℝ)
  have hc : IsCompact
      (c '' convexHull ℝ (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ))) := by
    rw [c.image_convexHull]
    exact ((σ.image (fun v => Finsupp.single v (1 : ℝ))).finite_toSet.image c).isCompact_convexHull
      ℝ
  have hind : Topology.IsInducing (fun x : StandardSimplex σ => (x.val : ι → ℝ)) :=
    Topology.IsInducing.induced _
  have hr : range (fun x : StandardSimplex σ => (x.val : ι → ℝ)) =
      c '' convexHull ℝ (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
    have hcoe : (fun x : StandardSimplex σ => (x.val : ι → ℝ)) = ⇑c ∘ Subtype.val :=
      funext fun x => by simp [c]
    rw [hcoe]
    exact (range_comp c Subtype.val).trans (congrArg (fun s => c '' s) Subtype.range_coe)
  refine ⟨hind.isCompact_iff.mpr ?_⟩
  rw [image_univ, hr]
  exact hc

/-- A geometric face is exactly the image of an abstract face under the coordinate embedding. -/
theorem mem_standardGeometricComplex_faces_iff (K : AbstractSimplicialComplex ι)
    (τ : Finset (ι →₀ ℝ)) :
    τ ∈ (standardGeometricComplex K).faces ↔
      ∃ σ ∈ K, σ.image (fun v => Finsupp.single v (1 : ℝ)) = τ := by
  classical
  simp only [standardGeometricComplex, Geometry.SimplicialComplex.onFinsupp,
    Geometry.SimplicialComplex.ofAffineIndependent, PreAbstractSimplicialComplex.map,
    Set.mem_image]
  aesop

/-- Include the realization of a face into the whole polyhedron. -/
noncomputable def faceInclusion (K : AbstractSimplicialComplex ι) (σ : Face K) :
    StandardSimplex σ.val → Realization K :=
  Set.inclusion (Geometry.SimplicialComplex.convexHull_subset_space
    (K := standardGeometricComplex K)
      ((mem_standardGeometricComplex_faces_iff K _).2 ⟨σ.val, σ.property, rfl⟩))

/-- A face inclusion does not change the underlying barycentric coordinates. -/
@[simp]
theorem faceInclusion_val (K : AbstractSimplicialComplex ι) (σ : Face K)
    (x : StandardSimplex σ.val) :
    (faceInclusion K σ x : ι →₀ ℝ) = x := by
  exact Set.coe_inclusion
    (Geometry.SimplicialComplex.convexHull_subset_space
      ((mem_standardGeometricComplex_faces_iff K _).2 ⟨σ.val, σ.property, rfl⟩)) x

/-- The weak topology on a realization, final with respect to all face inclusions. -/
instance (K : AbstractSimplicialComplex ι) : TopologicalSpace (Realization K) :=
  ⨆ σ : Face K, TopologicalSpace.coinduced (faceInclusion K σ) inferInstance

/-- Every face inclusion is continuous for the weak topology on the realization. -/
theorem continuous_faceInclusion (K : AbstractSimplicialComplex ι) (σ : Face K) :
    Continuous (faceInclusion K σ) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun τ : Face K =>
    TopologicalSpace.coinduced (faceInclusion K τ) inferInstance) σ)

/-- A map out of a realization is continuous exactly when its restriction to every face is
continuous. -/
theorem continuous_iff_faceInclusion {K : AbstractSimplicialComplex ι}
    {X : Type*} [TopologicalSpace X] {f : Realization K → X} :
    Continuous f ↔ ∀ σ : Face K, Continuous (f ∘ faceInclusion K σ) := by
  rw [continuous_iSup_dom]
  exact forall_congr' fun _ => continuous_coinduced_dom

/-- Barycentric coordinates are continuous for the weak topology, for any vertex type. -/
theorem continuous_realization_coe (K : AbstractSimplicialComplex ι) :
    Continuous (fun x : Realization K => (x.val : ι → ℝ)) := by
  apply continuous_iff_faceInclusion.mpr
  intro σ
  exact continuous_induced_dom.congr fun x => by
    exact congrArg (fun y : ι →₀ ℝ => (y : ι → ℝ)) (faceInclusion_val K σ x).symm

/-- The coordinate image of every abstract face is a face of the geometric complex. -/
theorem image_single_mem_standardGeometricComplex_faces {K : AbstractSimplicialComplex ι}
    {σ : Finset ι} (hσ : σ ∈ K) :
    σ.image (fun v => Finsupp.single v (1 : ℝ)) ∈ (standardGeometricComplex K).faces :=
  (mem_standardGeometricComplex_faces_iff K _).2 ⟨σ, hσ, rfl⟩

/-- A point belongs to the standard polyhedron exactly when it lies in the convex hull of the
coordinate image of some abstract face. -/
theorem mem_realization_iff {K : AbstractSimplicialComplex ι} {x : ι →₀ ℝ} :
    x ∈ (standardGeometricComplex K).space ↔
      ∃ σ ∈ K, x ∈
        convexHull ℝ (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨τ, hτ, hx⟩
    obtain ⟨σ, hσ, rfl⟩ := (mem_standardGeometricComplex_faces_iff K τ).1 hτ
    exact ⟨σ, hσ, hx⟩
  · rintro ⟨σ, hσ, hx⟩
    exact ⟨σ.image (fun v => Finsupp.single v (1 : ℝ)),
      image_single_mem_standardGeometricComplex_faces hσ, hx⟩

/-- Barycentric coordinates in a standard simplex are nonnegative. -/
theorem StandardSimplex.nonneg {σ : Finset ι} (x : StandardSimplex σ) (v : ι) :
    0 ≤ x.val v := by
  -- View the coordinate inequality as membership in a convex half-space.
  change x.val ∈ {y : ι →₀ ℝ | 0 ≤ y v}
  exact convexHull_min (by
      intro y hy
      simp only [Finset.coe_image, Set.mem_image] at hy
      obtain ⟨w, _, rfl⟩ := hy
      by_cases h : w = v <;> simp [h])
    (by
      intro y hy z hz a b ha hb _
      simp only [Set.mem_ofPred_eq, add_apply, smul_apply] at hy hz ⊢
      exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz))
    x.property

/-- The barycentric coordinates in a standard simplex sum to one. -/
theorem StandardSimplex.sum_eq_one {σ : Finset ι} (x : StandardSimplex σ) :
    x.val.sum (fun _ r => r) = 1 := by
  -- Use the linear-map form of coordinate summation required by the convexity API.
  change x.val.sum (fun _ => LinearMap.id (R := ℝ) (M := ℝ)) = 1
  change x.val ∈
    {y : ι →₀ ℝ | y.sum (fun _ => LinearMap.id (R := ℝ) (M := ℝ)) = 1}
  exact convexHull_min (by
      intro y hy
      simp only [Finset.coe_image, Set.mem_image] at hy
      obtain ⟨v, _, rfl⟩ := hy
      simp)
    (by
      intro y hy z hz a b _ _ hab
      simp only [Set.mem_ofPred_eq] at hy hz ⊢
      rw [Finsupp.sum_add_index]
      · rw [Finsupp.sum_smul_index_linearMap', Finsupp.sum_smul_index_linearMap', hy, hz]
        simpa [smul_eq_mul] using hab
      all_goals simp)
    x.property

/-- The support of a point in a standard simplex is contained in its vertex set. -/
theorem StandardSimplex.support_subset {σ : Finset ι} (x : StandardSimplex σ) :
    x.val.support ⊆ σ := by
  -- Express support containment as membership in the standard supported submodule.
  change (x.val.support : Set ι) ⊆ (σ : Set ι)
  change x.val ∈ Finsupp.supported ℝ ℝ (σ : Set ι)
  exact convexHull_min (by
    intro y hy
    simp only [Finset.coe_image, Set.mem_image] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    simpa [Finsupp.mem_supported] using hv) (Finsupp.supported ℝ ℝ (σ : Set ι)).convex x.property

/-- Membership in a standard simplex in terms of barycentric coordinates. -/
@[simp]
theorem mem_standardSimplex_iff {σ : Finset ι} {x : ι →₀ ℝ} :
    x ∈ convexHull ℝ
        ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set ι)) ↔
      (∀ v, 0 ≤ x v) ∧ x.sum (fun _ r => r) = 1 ∧ x.support ⊆ σ := by
  constructor
  · intro hx
    rw [← Finset.coe_image] at hx
    let x' : StandardSimplex σ := ⟨x, hx⟩
    exact ⟨StandardSimplex.nonneg x', StandardSimplex.sum_eq_one x',
      StandardSimplex.support_subset x'⟩
  · rintro ⟨hnonneg, hsum, hsupp⟩
    have hsum' :
        x.sum (fun _ => LinearMap.id (R := ℝ) (M := ℝ)) = 1 := by
      -- Put the coordinate-sum hypothesis in the linear-map form required by `Convex.sum_mem`.
      change x.sum (fun _ r => r) = 1
      exact hsum
    have hx := (convex_convexHull ℝ
        (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ))).sum_mem
      (fun v _ => hnonneg v) hsum'
      (fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.2 <|
        Finset.mem_image.2 ⟨v, hsupp hv, rfl⟩))
    have heq : (∑ i ∈ x.support, x i • Finsupp.single i (1 : ℝ)) = x := by
      simpa [Finsupp.sum] using x.sum_single
    rw [heq] at hx
    rw [Finset.coe_image] at hx
    exact hx

/-- A point of a standard simplex lies in the simplex spanned by its support. -/
theorem StandardSimplex.mem_convexHull_support {σ : Finset ι} (x : StandardSimplex σ) :
    x.val ∈ convexHull ℝ
      (x.val.support.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  have hx := (convex_convexHull ℝ _).sum_mem
    (fun v _ => StandardSimplex.nonneg x v)
    (by
      -- Return from the linear-map form expected by `Convex.sum_mem` to scalar summation.
      change x.val.sum (fun _ r => r) = 1
      exact StandardSimplex.sum_eq_one x)
    (fun v hv => subset_convexHull ℝ _ (by
      -- Re-express set membership in the finite image so `Finset.mem_image` applies.
      change Finsupp.single v 1 ∈
        (x.val.support.image (fun w => Finsupp.single w (1 : ℝ)) : Finset (ι →₀ ℝ))
      exact Finset.mem_image.2 ⟨v, hv, rfl⟩))
  have heq : (∑ i ∈ x.val.support, x.val i • Finsupp.single i (1 : ℝ)) = x.val := by
    simpa [Finsupp.sum] using x.val.sum_single
  rw [heq] at hx
  exact hx

/-- The support of a realization point is an abstract face. -/
theorem support_mem (K : AbstractSimplicialComplex ι) (x : Realization K) : x.val.support ∈ K := by
  obtain ⟨σ, hσ, hx⟩ := mem_realization_iff.1 x.property
  let hx' : StandardSimplex σ := ⟨x.val, hx⟩
  have hs : x.val.support ⊆ σ := by
    simpa [hx'] using StandardSimplex.support_subset hx'
  apply K.isRelLowerSet_faces.mem_of_le hσ
    hs
  exact
    (Finsupp.support_nonempty_iff.mpr <| by
      intro h
      have hs := StandardSimplex.sum_eq_one hx'
      have hs' : x.val.sum (fun _ r => r) = 1 := by
        simpa [hx'] using hs
      rw [h] at hs'
      simp at hs')

/-- The minimal abstract face carrying a point of the realization. -/
noncomputable def carrier (K : AbstractSimplicialComplex ι) (x : Realization K) : Face K :=
  ⟨x.val.support, support_mem K x⟩

/-- The vertices of the carrier are exactly the nonzero barycentric coordinates. -/
@[simp]
theorem carrier_val (K : AbstractSimplicialComplex ι) (x : Realization K) :
    (carrier K x).val = x.val.support :=
  (rfl)

/-- A realization point belongs to the closed simplex spanned by its carrier. -/
theorem mem_convexHull_carrier (K : AbstractSimplicialComplex ι) (x : Realization K) :
    x.val ∈ convexHull ℝ
      ((carrier K x).val.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  obtain ⟨σ, _, hx⟩ := mem_realization_iff.1 x.property
  rw [carrier_val]
  exact StandardSimplex.mem_convexHull_support ⟨x.val, hx⟩

/-- The barycentric coordinates of a point of the realization are nonnegative. -/
theorem Realization.nonneg (K : AbstractSimplicialComplex ι) (x : Realization K) (v : ι) :
    0 ≤ x.val v :=
  StandardSimplex.nonneg (σ := (carrier K x).val) ⟨x.val, mem_convexHull_carrier K x⟩ v

/-- The barycentric coordinates of a realization point sum to one. -/
@[simp]
theorem Realization.sum_eq_one (K : AbstractSimplicialComplex ι) (x : Realization K) :
    x.val.sum (fun _ r => r) = 1 :=
  StandardSimplex.sum_eq_one ⟨x.val, mem_convexHull_carrier K x⟩

/-- A realization point lies in the closed simplex of every finite vertex set containing its
support. -/
theorem Realization.mem_convexHull_of_support_subset (K : AbstractSimplicialComplex ι)
    (x : Realization K) {σ : Finset ι} (hx : x.val.support ⊆ σ) :
    x.val ∈ convexHull ℝ (σ.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  rw [Finset.coe_image]
  exact mem_standardSimplex_iff.mpr ⟨Realization.nonneg K x, Realization.sum_eq_one K x, hx⟩

/-- A realization point lying in the closed simplex of a face is the image under the face
inclusion of its own barycentric coordinates. With `mem_convexHull_carrier`, every point lies in
the closed simplex of its carrier. -/
@[simp]
theorem faceInclusion_mk_val (K : AbstractSimplicialComplex ι) (σ : Face K) (x : Realization K)
    (hx : x.val ∈ convexHull ℝ (σ.val.image (fun v => Finsupp.single v (1 : ℝ)) :
      Set (ι →₀ ℝ))) :
    faceInclusion K σ ⟨x.val, hx⟩ = x :=
  Subtype.ext (faceInclusion_val K σ _)

namespace RealizationCell

variable {K : AbstractSimplicialComplex ι} {n : ℕ}

variable [LinearOrder ι]

end RealizationCell

end AbstractSimplicialComplex
