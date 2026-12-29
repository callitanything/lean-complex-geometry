/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/SimplicialSet/TopAdj.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Naturality of singular simplices

`TopCat.toSSetObjEquiv_μ_apply` evaluates the native product of singular simplices, and
`TopCat.toSSetObjEquiv_yonedaEquiv_symm_app` evaluates a classified simplex in every universe.

The identification of singular simplices with continuous maps from standard simplices commutes
with continuous maps, which act by postcomposition; in particular, so does the identification of
points with singular zero-simplices. A face of the singular simplex of a map is the singular
simplex of any map agreeing with it on the facet (`TauCeti.TopCat.δ_toSSetObjEquiv_symm_eq`), and
faces of singular simplices obtained by precomposition with affine simplices are expressed in
terms of their vertex maps.
This transfers naturality of simplicial vertex classes to singular homology, giving naturality
of the basepoint section of the augmentation in `TauCeti.singularHomology₀Section_naturality`.
Along an inducing map, a singular simplex of the target is induced from the source exactly when
its image lies in the range (`Topology.IsInducing.mem_range_toSSet_map_app_iff`).

Singular `1`-simplices are paths: a map from the unit interval gives a singular `1`-simplex
(`TauCeti.TopCat.simplex₁`) along the parametrization `Convexity.StdSimplex.homeomorphI` of the
standard `1`-simplex, with faces its endpoints, and conversely a singular `1`-simplex is a path
from its first to its last vertex (`TauCeti.TopCat.path₁`).

A morphism `Δ[m] ⟶ Sing X` is determined by its underlying continuous map
(`TauCeti.TopCat.hom_ext_stdSimplex`), its faces are its restrictions to the facets
(`TauCeti.TopCat.toSSetObjEquiv_yonedaEquiv_δ_comp_apply`), and the constant morphism at a point
is the constant map (`TauCeti.TopCat.toSSetObjEquiv_yonedaEquiv_const_apply`).

Dually, the unit of the adjunction `sSetTopAdj` gives every `n`-simplex `x` of a simplicial set `X`
a continuous map from the standard simplex to the realization `|X|`; its value at the barycentric
coordinates `w` is the point `SSet.toTopObjMk x w`. These points are natural in `X` and in the
simplex, and continuous maps out of `|X|` are determined by their values on them
(`SSet.toTop_hom_ext`). In particular, the singular simplices of the unit interval given by the
simplices `⦋n⦌ ⟶ ⦋1⦌` of `Δ[1]` through `SSet.stdSimplex.toSSetObjI` are affine in barycentric
coordinates (`SSet.stdSimplex.coe_homeomorph_toSSetObjEquiv_toSSetObjI_app`). On a standard simplex,
the classifying map of a simplex acts via `SSet.toTopObjMk`
(`SSet.toTop_map_yonedaEquiv_symm_toTopHomeo_symm`), face inclusions act on barycentric coordinates
(`SSet.toTopHomeo_toTop_map_δ`), `|Δ[n]|` is compact and Hausdorff, and the realization of the
empty subcomplex `⊥` is initial (`SSet.isInitialToTopBot`).
-/

public section

open CategoryTheory Simplicial Convexity

universe u

namespace TauCeti.TopCat

/-- Mapping the singular vertex of a point gives the singular vertex of its image. -/
@[simp]
lemma toSSet_map_app_toSSetObj₀Equiv_symm {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    (TopCat.toSSet.map f).app (Opposite.op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm x) =
      TopCat.toSSetObj₀Equiv.symm (f x) := rfl

/-- The map of singular simplicial sets induced by a continuous map acts on singular simplices
by postcomposition. -/
@[simp]
lemma toSSetObjEquiv_toSSet_map_app {X Y : TopCat.{u}} (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) :
    Y.toSSetObjEquiv n ((TopCat.toSSet.map f).app n σ) =
      (ConcreteCategory.hom f).comp (X.toSSetObjEquiv n σ) := rfl

/-- The map of singular simplicial sets induced by a continuous map sends the singular simplex
of a continuous map `g` from a standard simplex to that of its composite with the map. -/
@[simp]
lemma toSSet_map_app_toSSetObjEquiv_symm {X Y : TopCat.{u}} (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (g : C(StdSimplex ℝ (Fin (n.unop.len + 1)), X)) :
    (TopCat.toSSet.map f).app n ((X.toSSetObjEquiv n).symm g) =
      (Y.toSSetObjEquiv n).symm ((ConcreteCategory.hom f).comp g) := rfl

/-- Precomposing a singular simplex with the affine simplex with vertices `v`, and then with
the inclusion of a facet, is precomposing it with the affine simplex with the restricted vertices.
-/
@[simp]
lemma δ_toSSetObjEquiv_symm_comp_affineMapMk {X : TopCat.{u}} {m n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (m + 1)), X)) (v : Fin (n + 2) → StdSimplex ℝ (Fin (m + 1)))
    (k : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ k ((X.toSSetObjEquiv _).symm
        (σ.comp (StdSimplex.continuousAffineMapMk v))) =
      (X.toSSetObjEquiv _).symm (σ.comp
        (StdSimplex.continuousAffineMapMk (v ∘ k.succAbove))) := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  simp [StdSimplex.affineMapMk_apply]

/-- Precomposing a facet of a singular simplex with the affine simplex with vertices `v` is
precomposing the singular simplex with the affine simplex with the pushed-forward vertices. -/
@[simp]
lemma toSSetObjEquiv_symm_comp_affineMapMk_δ {X : TopCat.{u}} {m n : ℕ}
    (σ : TopCat.toSSet.obj X _⦋m + 1⦌)
    (v : Fin (n + 1) → StdSimplex ℝ (Fin (m + 1))) (j : Fin (m + 2)) :
    (X.toSSetObjEquiv (.op ⦋n⦌)).symm ((X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ j σ)).comp
        (StdSimplex.continuousAffineMapMk v)) =
      (X.toSSetObjEquiv (.op ⦋n⦌)).symm ((X.toSSetObjEquiv _ σ).comp
        (StdSimplex.continuousAffineMapMk (StdSimplex.map j.succAbove ∘ v))) := by
  apply (X.toSSetObjEquiv _).injective
  ext z
  have h := congr($(StdSimplex.comp_affineMapMk (R := ℝ) (StdSimplex.affineMap j.succAbove) v) z)
  simp only [ConvexSpace.AffineMap.coe_comp, Function.comp_apply,
    StdSimplex.coe_affineMap] at h
  simp [h]

section OneSimplex

open unitInterval

noncomputable section

variable {X : TopCat.{u}}

end

end OneSimplex

end TauCeti.TopCat

namespace SSet

variable {X Y : SSet.{u}}

/-- The point of the geometric realization `|X|` with barycentric coordinates `w` in the
realization of the `n`-simplex `x` of `X`: the value at `w` of the singular simplex
`(sSetTopAdj.unit.app X).app _ x` of `|X|`. -/
noncomputable def toTopObjMk {n : ℕ} (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    |X| :=
  TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app X).app _ x) w

/-- The point `toTopObjMk x w` is the value at `w` of the singular simplex of `|X|` given by `x`
under the unit of the adjunction. -/
lemma toTopObjMk_def {n : ℕ} (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopObjMk x w = TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app X).app _ x) w :=
  (rfl)

/-- The value of a continuous map out of `|X|` at the point of a simplex is the value of the
corresponding singular simplex. -/
lemma apply_toTopObjMk {T : TopCat.{u}} (F : |X| ⟶ T) {n : ℕ} (x : X _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    F (toTopObjMk x w) = TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.homEquiv X T F).app _ x) w := by
  rw [Adjunction.homEquiv_unit, NatTrans.comp_app, ConcreteCategory.comp_apply,
    TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply, toTopObjMk]

open Opposite in
/-- The singular simplex of the unit interval given by an `n`-simplex `α : ⦋n⦌ ⟶ ⦋1⦌` of `Δ[1]`
under `SSet.stdSimplex.toSSetObjI` is affine in barycentric coordinates: at `w` its value is the
total weight of the vertices that `α` sends to `1`. -/
lemma stdSimplex.coe_homeomorph_toSSetObjEquiv_toSSetObjI_app {n : ℕ}
    (α : (Δ[1] : SSet.{u}) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    (TopCat.I.homeomorph
        (TopCat.I.toSSetObjEquiv _ (stdSimplex.toSSetObjI.app (op ⦋n⦌) α) w) : ℝ) =
      (w.map (stdSimplex.objEquiv α)).weights 1 := by
  rw [stdSimplex.toSSetObjI, ← apply_toTopObjMk, toTopObjMk_def]
  have hunit := sSetTopAdj_unit_app_app_down Δ[1] (op ⦋n⦌) α
  rw [yonedaEquiv.symm_apply_eq.2
    (by rw [yonedaEquiv_map, Equiv.symm_apply_apply])] at hunit
  have hnat := SimplexCategory.toTopHomeo_naturality_apply.{u} (stdSimplex.objEquiv α)
    ((SimplexCategory.toTopHomeo ⦋n⦌).symm w)
  rw [Homeomorph.apply_symm_apply] at hnat
  -- Evaluate `hunit` at the point `ULift.up w` of `SimplexCategory.toTop.obj ⦋n⦌`; on the left
  -- this is the singular simplex at `w`, and `toTopSimplex.inv` sends it to `toTopHomeo.symm w`.
  rw [show TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app Δ[1]).app (op ⦋n⦌) α) w =
      toTop.map (stdSimplex.map (stdSimplex.objEquiv α)) ((SimplexCategory.toTopHomeo ⦋n⦌).symm w)
    from ConcreteCategory.congr_hom hunit (ULift.up w)]
  -- `toTopObjIsoI` is by definition `toTopHomeo ⦋1⦌` followed by `StdSimplex.homeomorphI` and the
  -- `ULift` of the unit interval, which `TopCat.I.homeomorph` removes.
  change ((StdSimplex.homeomorphI ((SimplexCategory.toTopHomeo ⦋1⦌) _)) : ℝ) = _
  rw [hnat]
  exact StdSimplex.homeomorphI_apply_coe _

end SSet

namespace Topology.IsInducing

open TauCeti.TopCat in
/-- A singular simplex of `X` is induced from `Y` along an inducing map `f : Y ⟶ X` exactly when
its image lies in the range of `f`. -/
lemma mem_range_toSSet_map_app_iff {X Y : TopCat.{u}} {f : Y ⟶ X} (hf : IsInducing f)
    (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ Set.range ((TopCat.toSSet.map f).app n) ↔
      Set.range (X.toSSetObjEquiv n σ) ⊆ Set.range f := by
  constructor
  · rintro ⟨τ, rfl⟩
    rw [toSSetObjEquiv_toSSet_map_app, ContinuousMap.coe_comp, Set.range_comp]
    exact Set.image_subset_range _ _
  · intro h
    choose g hg using fun t ↦ h (Set.mem_range_self t)
    have hgc : Continuous g := hf.continuous_iff.mpr (by
      convert (X.toSSetObjEquiv n σ).continuous using 1
      exact funext hg)
    refine ⟨(Y.toSSetObjEquiv n).symm ⟨g, hgc⟩, ?_⟩
    rw [toSSet_map_app_toSSetObjEquiv_symm, Equiv.symm_apply_eq]
    ext t
    exact hg t

end Topology.IsInducing

namespace TopCat

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Convexity
open scoped Simplicial

end TopCat
