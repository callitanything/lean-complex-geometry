/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Sheaves/Cech/Cocycle/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
public import TauCeti.CategoryTheory.Thin
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.Tactic.LinearCombination

/-!
# Degree one Čech cohomology of a cover as cocycles modulo coboundaries

Let `P` be a presheaf of `R`-modules on a topological space `X` and `U : ι → Opens X` a family of
opens. Mathlib's Čech complex `(cechComplexFunctor U).obj P` has as degree `n` term a categorical
product, over `a : Fin (n + 1) → ι`, of the values of `P` on categorical products of members.
This file describes its degree one cohomology in the classical form (Forster, §12):
`H¹(U, P) = Z¹(U, P) / B¹(U, P)`, where a one-cochain is a family `c i j ∈ P(U i ∩ U j)`, a
cocycle satisfies `c j k - c i k + c i j = 0` on `U i ∩ U j ∩ U k`, and a coboundary is a family
`b j - b i` with `b i ∈ P(U i)`. Repeated indices are allowed, as in the full Čech complex, and
the sign convention is the one of Mathlib's alternating coface sums (and of
`TauCeti.BergmanSpace.Cech.d₁₂`).

No finiteness of the index type and no covering hypothesis is needed. The cochains, cocycles and
their maps make sense for modules in any universe; the comparison with Mathlib's Čech complex takes
the modules in a universe `max w v` containing the index type `ι : Type w`, so that the products of
the Čech complex exist. For `ι = Fin 2` this allows modules in any universe.

## Main definitions

* `TauCeti.Topology.CechOne.d₀₁`, `TauCeti.Topology.CechOne.d₁₂`: the Čech differentials in degrees
  zero and one, on families of sections over the members and their pairwise intersections.
* `TauCeti.Topology.CechOne.cocycles₁ P U`: the submodule of one-cocycles, the kernel of `d₁₂`.
* `TauCeti.Topology.CechOne.coboundary P U`: the coboundary map from zero-cochains to cocycles.
* `TauCeti.Topology.CechOne.toHomology P U`: the class of a cocycle in the degree one cohomology
  of Mathlib's Čech complex.
* `TauCeti.Topology.CechOne.homologyLinearEquiv P U`: cocycles modulo coboundaries are isomorphic
  to that cohomology.
* `TauCeti.Topology.CechOne.cochainsMap₀ φ`, `TauCeti.Topology.CechOne.cochainsMap₁ φ` and
  `TauCeti.Topology.CechOne.cocyclesMap₁ φ`: the maps of cochains and cocycles induced by a
  refinement `φ`.
* `TauCeti.Topology.CechOne.cochainsMap₀OfHom U α`, `TauCeti.Topology.CechOne.cochainsMap₁OfHom U α`
  and `TauCeti.Topology.CechOne.cocyclesMap₁OfHom U α`: the maps induced by a morphism of
  presheaves `α`.

## Main results

* `TauCeti.Topology.CechOne.apply_self_eq_zero` and `TauCeti.Topology.CechOne.apply_swap`: a
  cocycle vanishes on the diagonal and is alternating.
* `TauCeti.Topology.CechOne.toHomology_eq_homologyπ`: the class of a cocycle `c` is the class of
  any Čech one-cycle whose coordinates are the restrictions of `c`.
* `TauCeti.Topology.CechOne.toHomology_surjective`, `TauCeti.Topology.CechOne.ker_toHomology` and
  `TauCeti.Topology.CechOne.toHomology_eq_iff`: every class is represented by a cocycle, and two
  cocycles have the same class exactly when they differ by a coboundary.
* `TauCeti.Topology.CechOne.cocyclesMap₁_id`, `TauCeti.Topology.CechOne.cocyclesMap₁_comp`,
  `TauCeti.Topology.CechOne.cocyclesMap₁OfHom_id` and
  `TauCeti.Topology.CechOne.cocyclesMap₁OfHom_comp`: the maps of cocycles are functorial; they
  send coboundaries to coboundaries (`TauCeti.Topology.CechOne.cocyclesMap₁_coboundary`) and
  commute with each other (`TauCeti.Topology.CechOne.cocyclesMap₁OfHom_comp_cocyclesMap₁`).
* `TauCeti.Topology.CechOne.exists_d₀₁_eq_of_d₀₁_eq_cochainsMap₁`: for a sheaf, a cocycle whose
  restriction along a refinement by an open cover is a coboundary is already a coboundary; that is,
  refinement is injective in degree one (Forster, Lemma 12.4).
* `TauCeti.Topology.CechOne.toHomology_cocyclesMap₁`: compatibility with the map
  `HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap P φ) 1` on Čech
  cohomology induced by a refinement `φ`.
* `TauCeti.Topology.CechOne.toHomology_cocyclesMap₁OfHom`: compatibility with the map induced by a
  morphism of presheaves.
* `TauCeti.Topology.CechOne.subsingleton_homology_one_iff`: the degree one cohomology vanishes if
  and only if every cocycle is a coboundary.
* `TauCeti.Topology.CechOne.subsingleton_homology_one_fin_two_iff`: for a family of two opens, the
  degree one cohomology vanishes if and only if every section over `U 0 ∩ U 1` is a difference of
  restrictions; this is the elementwise description of
  `TauCeti.CategoryTheory.quasiIso_cechAugmentation_fin_two_iff_isSheafFor_and_surjective` in
  degree one.
* `TauCeti.Topology.CechOne.subsingleton_homology_one_of_le` and
  `TauCeti.Topology.CechOne.subsingleton_homology_one_const`: if one member contains all the
  others, or if the family is constant, the degree one cohomology vanishes.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §12, including Lemma 12.4 for the injectivity of refinement in degree one.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u r v w

namespace TauCeti.Topology.CechOne

variable {X : TopCat.{u}} {R : Type r} [Ring R]

section Cochains

variable (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{v} R) {ι : Type w} (U : ι → Opens X)

/-! ### Cochains, cocycles and coboundaries -/

/-- The Čech differential on zero-cochains: `(d₀₁ b) i j = b j - b i` on `U i ∩ U j`. -/
def d₀₁ : (∀ i, P.obj (op (U i))) →ₗ[R] ∀ i j, P.obj (op (U i ⊓ U j)) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    (P.map (homOfLE inf_le_right).op).hom ∘ₗ LinearMap.proj j -
      (P.map (homOfLE inf_le_left).op).hom ∘ₗ LinearMap.proj i

@[simp]
theorem d₀₁_apply (b : ∀ i, P.obj (op (U i))) (i j : ι) :
    d₀₁ P U b i j = P.map (homOfLE inf_le_right).op (b j) - P.map (homOfLE inf_le_left).op (b i) :=
  (rfl)

/-- The Čech differential on one-cochains: `(d₁₂ c) i j k = c j k - c i k + c i j` on
`U i ∩ U j ∩ U k`. -/
def d₁₂ : (∀ i j, P.obj (op (U i ⊓ U j))) →ₗ[R] ∀ i j k, P.obj (op (U i ⊓ U j ⊓ U k)) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦ LinearMap.pi fun k ↦
    (P.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op).hom ∘ₗ
        (LinearMap.proj k ∘ₗ LinearMap.proj j) -
      (P.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op).hom ∘ₗ
        (LinearMap.proj k ∘ₗ LinearMap.proj i) +
      (P.map (homOfLE inf_le_left).op).hom ∘ₗ (LinearMap.proj j ∘ₗ LinearMap.proj i)

@[simp]
theorem d₁₂_apply (c : ∀ i j, P.obj (op (U i ⊓ U j))) (i j k : ι) :
    d₁₂ P U c i j k =
      P.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (c j k) -
        P.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (c i k) +
        P.map (homOfLE inf_le_left).op (c i j) :=
  (rfl)

/-- The one-cocycles: one-cochains whose alternating sum vanishes on every triple
intersection. -/
def cocycles₁ : Submodule R (∀ i j, P.obj (op (U i ⊓ U j))) :=
  LinearMap.ker (d₁₂ P U)

/-- The one-cocycles are the kernel of the differential `d₁₂`. -/
theorem cocycles₁_def : cocycles₁ P U = LinearMap.ker (d₁₂ P U) :=
  (rfl)

theorem mem_cocycles₁_iff {c : ∀ i j, P.obj (op (U i ⊓ U j))} :
    c ∈ cocycles₁ P U ↔ ∀ i j k,
      P.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (c j k) -
        P.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (c i k) +
        P.map (homOfLE inf_le_left).op (c i j) = 0 := by
  simp only [cocycles₁_def, LinearMap.mem_ker, funext_iff, d₁₂_apply, Pi.zero_apply]

/-! ### Maps of cochains

A refinement `φ` of `U` by `V` and a morphism of presheaves `α` act on cochains. These maps
commute with the differentials and with each other, and are functorial. -/

section Refinement

variable {P U} {κ : Type w} {V : κ → Opens X}
  (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U)

variable {μ : Type w} {W : μ → Opens X} (ψ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ V)

end Refinement

section Sheaf

/-! For a sheaf, the gluing of local sections shows that restriction of cocycles along a
refinement by an open cover detects coboundaries (Forster, §12, Lemma 12.4). -/

end Sheaf

section Presheaf

variable {P} {Q : (Opens X)ᵒᵖ ⥤ ModuleCat.{v} R} (α : P ⟶ Q)

variable {S : (Opens X)ᵒᵖ ⥤ ModuleCat.{v} R} (β : Q ⟶ S)

variable {U} {κ : Type w} {V : κ → Opens X} (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U)

end Presheaf

end Cochains

/-! ### Comparison with Mathlib's Čech complex

From here on the modules live in a universe `max w v` containing the index type, so that the
categorical products of the Čech complex exist. The degree `n` term of
`(cechComplexFunctor U).obj P` is a categorical product of `R`-modules, whose elements are
determined by their coordinates (`coord`). Its factors are the values of `P` on categorical
products of members, which in `Opens X` are the intersections. The maps `toCochains₀`,
`toCochains₁` and `toCochains₂` read off the restrictions of the coordinates indexed by `![i]`,
`![i, j]` and `![i, j, k]`; in degrees zero and one, `ofCochains₀` and `ofCochains₁` go back. -/

section Comparison

variable (P : (Opens X)ᵒᵖ ⥤ ModuleCat.{max w v} R) {ι : Type w} (U : ι → Opens X)

/-- Mathlib's Čech complex of `P` for `U`. -/
private abbrev K : CochainComplex (ModuleCat.{max w v} R) ℕ := (cechComplexFunctor U).obj P

/-- The coordinate of a Čech cochain indexed by `a`. -/
private def coord {n : ℕ} (a : Fin (n + 1) → ι) :
    (K P U).X n →ₗ[R] P.obj (op (∏ᶜ fun j ↦ U (a j))) :=
  (Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom

/-- The Čech cochain with prescribed coordinates. -/
private def mk (n : ℕ) :
    (∀ a : Fin (n + 1) → ι, P.obj (op (∏ᶜ fun j ↦ U (a j)))) →ₗ[R] (K P U).X n :=
  (ModuleCat.piIsoPi fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))).inv.hom

private lemma coord_mk {n : ℕ} (f : ∀ a : Fin (n + 1) → ι, P.obj (op (∏ᶜ fun j ↦ U (a j))))
    (a : Fin (n + 1) → ι) : coord P U a (mk P U n f) = f a :=
  congr($(ModuleCat.piIsoPi_inv_kernel_ι
    (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom f)

/-- The coordinate of a Čech cochain is its product coordinate through `cechXIso`. -/
private lemma coord_eq_π_cechXIso_hom {n : ℕ} (a : Fin (n + 1) → ι) (x : (K P U).X n) :
    coord P U a x = Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a
      ((CategoryTheory.cechXIso U P n).hom x) := by
  rw [← ConcreteCategory.comp_apply, CategoryTheory.cechXIso_hom_π, coord]
  -- Both sides apply the projection `Pi.π _ a`: as a linear map on the left, as a morphism of
  -- `ModuleCat` on the right.
  rfl

/-- A Čech cochain is determined by its coordinates. -/
private lemma ext_coord {n : ℕ} {x y : (K P U).X n} (h : ∀ a, coord P U a x = coord P U a y) :
    x = y :=
  CategoryTheory.cechComplexFunctor_obj_X_ext U P fun a ↦ by
    rw [← coord_eq_π_cechXIso_hom, ← coord_eq_π_cechXIso_hom]
    exact h a

/-- The morphism to a categorical product of members from an open contained in each of them. -/
private def liftHom {n : ℕ} (a : Fin (n + 1) → ι) {W : Opens X} (h : ∀ j, W ≤ U (a j)) :
    W ⟶ ∏ᶜ fun j ↦ U (a j) :=
  Pi.lift fun j ↦ homOfLE (h j)

private lemma le_π {n : ℕ} (a : Fin (n + 1) → ι) (j : Fin (n + 1)) :
    (∏ᶜ fun j ↦ U (a j)) ≤ U (a j) :=
  leOfHom (Pi.π _ j)

/-- Zero-cochains of the Čech complex as families of sections over the members. -/
private def toCochains₀ : (K P U).X 0 →ₗ[R] ∀ i, P.obj (op (U i)) :=
  LinearMap.pi fun i ↦
    (P.map (liftHom U (fun _ : Fin 1 ↦ i) fun _ ↦ le_rfl).op).hom ∘ₗ coord P U _

/-- One-cochains of the Čech complex as families of sections over pairwise intersections. -/
private def toCochains₁ : (K P U).X 1 →ₗ[R] ∀ i j, P.obj (op (U i ⊓ U j)) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    (P.map (liftHom U ![i, j] (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)).op).hom ∘ₗ
      coord P U _

/-- Two-cochains of the Čech complex as families of sections over triple intersections. -/
private def toCochains₂ : (K P U).X 2 →ₗ[R] ∀ i j k, P.obj (op (U i ⊓ U j ⊓ U k)) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦ LinearMap.pi fun k ↦
    (P.map (liftHom U ![i, j, k] (Fin.forall_fin_succ.2
      ⟨inf_le_left.trans inf_le_left, Fin.forall_fin_two.2
        ⟨inf_le_left.trans inf_le_right, inf_le_right⟩⟩)).op).hom ∘ₗ coord P U _

/-- The Čech zero-cochain with the given restrictions to the members. -/
private def ofCochains₀ : (∀ i, P.obj (op (U i))) →ₗ[R] (K P U).X 0 :=
  mk P U 0 ∘ₗ LinearMap.pi fun a ↦ (P.map (homOfLE (le_π U a 0)).op).hom ∘ₗ LinearMap.proj (a 0)

/-- The Čech one-cochain with the given restrictions to the pairwise intersections. -/
private def ofCochains₁ : (∀ i j, P.obj (op (U i ⊓ U j))) →ₗ[R] (K P U).X 1 :=
  mk P U 1 ∘ₗ LinearMap.pi fun a ↦
    (P.map (homOfLE (le_inf (le_π U a 0) (le_π U a 1))).op).hom ∘ₗ
      (LinearMap.proj (a 1) ∘ₗ LinearMap.proj (a 0))

private lemma toCochains₀_apply (x : (K P U).X 0) (i : ι) :
    toCochains₀ P U x i =
      P.map (liftHom U (fun _ : Fin 1 ↦ i) fun _ ↦ le_rfl : U i ⟶ _).op (coord P U _ x) :=
  (rfl)

private lemma toCochains₁_apply (x : (K P U).X 1) (i j : ι) :
    toCochains₁ P U x i j =
      P.map (liftHom U ![i, j] (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩) :
        U i ⊓ U j ⟶ _).op (coord P U ![i, j] x) :=
  (rfl)

private lemma toCochains₂_apply (x : (K P U).X 2) (i j k : ι) :
    toCochains₂ P U x i j k =
      P.map (liftHom U ![i, j, k] (Fin.forall_fin_succ.2
        ⟨inf_le_left.trans inf_le_left, Fin.forall_fin_two.2
          ⟨inf_le_left.trans inf_le_right, inf_le_right⟩⟩) : U i ⊓ U j ⊓ U k ⟶ _).op
        (coord P U ![i, j, k] x) :=
  (rfl)

private lemma coord_ofCochains₀ (b : ∀ i, P.obj (op (U i))) (a : Fin 1 → ι) :
    coord P U a (ofCochains₀ P U b) = P.map (homOfLE (le_π U a 0)).op (b (a 0)) :=
  coord_mk P U _ a

private lemma coord_ofCochains₁ (c : ∀ i j, P.obj (op (U i ⊓ U j))) (a : Fin 2 → ι) :
    coord P U a (ofCochains₁ P U c) =
      P.map (homOfLE (le_inf (le_π U a 0) (le_π U a 1))).op (c (a 0) (a 1)) :=
  coord_mk P U _ a

/-- A restriction of a restriction of the coordinate indexed by `b` back to the product indexed by
an equal tuple is that coordinate. -/
private lemma map_map_coord_eq_self {n : ℕ} {a b : Fin (n + 1) → ι} (h : b = a) {W : Opens X}
    (f : (∏ᶜ fun j ↦ U (a j)) ⟶ W) (g : W ⟶ ∏ᶜ fun j ↦ U (b j)) (x : (K P U).X n) :
    P.map f.op (P.map g.op (coord P U b x)) = coord P U a x := by
  subst h
  rw [Functor.map_map_apply P g.op f.op (𝟙 _), Functor.map_apply_eq_self]

private lemma toCochains₀_ofCochains₀ (b : ∀ i, P.obj (op (U i))) :
    toCochains₀ P U (ofCochains₀ P U b) = b := by
  funext i
  rw [toCochains₀_apply, coord_ofCochains₀, Functor.map_map_apply P _ _ (𝟙 _),
    Functor.map_apply_eq_self]

private lemma toCochains₁_ofCochains₁ (c : ∀ i j, P.obj (op (U i ⊓ U j))) :
    toCochains₁ P U (ofCochains₁ P U c) = c := by
  funext i j
  rw [toCochains₁_apply, coord_ofCochains₁]
  exact (Functor.map_map_apply P _ _ (𝟙 _) _).trans
    (Functor.map_apply_eq_self P _ _)

private lemma ofCochains₁_toCochains₁ (x : (K P U).X 1) :
    ofCochains₁ P U (toCochains₁ P U x) = x := by
  refine ext_coord P U fun a ↦ ?_
  rw [coord_ofCochains₁, toCochains₁_apply]
  exact map_map_coord_eq_self P U (funext fun j ↦ by fin_cases j <;> rfl) _ _ x

private lemma toCochains₁_injective : Function.Injective (toCochains₁ P U) :=
  Function.LeftInverse.injective (ofCochains₁_toCochains₁ P U)

private lemma toCochains₂_injective : Function.Injective (toCochains₂ P U) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine ext_coord P U fun a ↦ ?_
  have h := congrFun (congrFun (congrFun hx (a 0)) (a 1)) (a 2)
  rw [toCochains₂_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply] at h
  have h' := congrArg (P.map (homOfLE (le_inf (le_inf (le_π U a 0) (le_π U a 1))
    (le_π U a 2))).op) h
  rw [map_zero, map_map_coord_eq_self P U (funext fun j ↦ by fin_cases j <;> rfl)] at h'
  rw [h', map_zero]

/-- Restrictions of restrictions of coordinates indexed by equal tuples agree. -/
private lemma map_map_coord_eq {n : ℕ} {b b' : Fin (n + 1) → ι} (h : b = b') {W W₁ W₂ : Opens X}
    (f : W ⟶ W₁) (g : W₁ ⟶ ∏ᶜ fun j ↦ U (b j)) (f' : W ⟶ W₂) (g' : W₂ ⟶ ∏ᶜ fun j ↦ U (b' j))
    (x : (K P U).X n) :
    P.map f.op (P.map g.op (coord P U b x)) = P.map f'.op (P.map g'.op (coord P U b' x)) := by
  subst h
  exact Functor.map_map_apply_eq_map_map_apply P _ _ _ _ _

/-- The coordinates of the Čech differential, as an alternating sum of restrictions. -/
private lemma coord_d {n : ℕ} (x : (K P U).X n) (k : Fin (n + 2) → ι) :
    coord P U k ((K P U).d n (n + 1) x) =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
        P.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (m.succAbove x)).op
          (coord P U (k ∘ m.succAbove) x) := by
  have h := congr($(TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π U P n k).hom x)
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul] at h
  exact h.trans ((LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun m _ ↦ rfl))

private lemma toCochains₁_d (y : (K P U).X 0) :
    toCochains₁ P U ((K P U).d 0 1 y) = d₀₁ P U (toCochains₀ P U y) := by
  funext i j
  rw [toCochains₁_apply, coord_d, Fin.sum_univ_two, d₀₁_apply, toCochains₀_apply,
    toCochains₀_apply]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    ← sub_eq_add_neg, map_sub]
  congr 1 <;> refine map_map_coord_eq P U ?_ _ _ _ _ _ <;> funext t <;> fin_cases t <;> rfl

private lemma toCochains₂_d (x : (K P U).X 1) :
    toCochains₂ P U ((K P U).d 1 2 x) = d₁₂ P U (toCochains₁ P U x) := by
  funext i j k
  rw [toCochains₂_apply, coord_d, Fin.sum_univ_three, d₁₂_apply, toCochains₁_apply,
    toCochains₁_apply, toCochains₁_apply]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
    map_add, ← sub_eq_add_neg, map_sub, neg_one_sq]
  congr 1
  · congr 1 <;> refine map_map_coord_eq P U ?_ _ _ _ _ _ <;> funext t <;> fin_cases t <;> rfl
  · refine map_map_coord_eq P U ?_ _ _ _ _ _
    funext t
    fin_cases t <;> rfl

private lemma d_ofCochains₁ {c : ∀ i j, P.obj (op (U i ⊓ U j))} (hc : c ∈ cocycles₁ P U) :
    (K P U).d 1 2 (ofCochains₁ P U c) = 0 :=
  toCochains₂_injective P U (by
    rw [toCochains₂_d, toCochains₁_ofCochains₁, map_zero]
    exact LinearMap.mem_ker.1 hc)

private lemma toCochains₁_mem {w : (K P U).X 1} (hw : (K P U).d 1 2 w = 0) :
    toCochains₁ P U w ∈ cocycles₁ P U := by
  rw [cocycles₁_def, LinearMap.mem_ker, ← toCochains₂_d, hw, map_zero]

private lemma d_ofCochains₀ (b : ∀ i, P.obj (op (U i))) :
    (K P U).d 0 1 (ofCochains₀ P U b) = ofCochains₁ P U (d₀₁ P U b) :=
  toCochains₁_injective P U (by
    rw [toCochains₁_d, toCochains₀_ofCochains₀, toCochains₁_ofCochains₁])

/-! ### Cocycles compute degree one Čech cohomology -/

/-- The class in degree one Čech cohomology of a one-cocycle. -/
def toHomology : cocycles₁ P U →ₗ[R] ((cechComplexFunctor U).obj P).homology 1 :=
  (K P U).moduleCatHomologyClass (CochainComplex.next ℕ 1)
    (ofCochains₁ P U ∘ₗ (cocycles₁ P U).subtype) fun c ↦ d_ofCochains₁ P U c.property

/-- Every degree one Čech cohomology class is the class of a cocycle. -/
theorem toHomology_surjective : Function.Surjective (toHomology P U) :=
  (K P U).moduleCatHomologyClass_surjective _ _ _ fun x hx ↦
    ⟨⟨_, toCochains₁_mem P U hx⟩, ofCochains₁_toCochains₁ P U x⟩

/-- A cocycle has zero class in degree one Čech cohomology if and only if it is the differential of
a zero-cochain. -/
theorem toHomology_eq_zero_iff (c : cocycles₁ P U) :
    toHomology P U c = 0 ↔ ∃ b, d₀₁ P U b = c := by
  rw [toHomology, HomologicalComplex.moduleCatHomologyClass_eq_zero_iff
    (hp := CochainComplex.prev_nat_succ 0)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨toCochains₀ P U y, ?_⟩
    rw [← toCochains₁_d, hy, LinearMap.comp_apply, Submodule.subtype_apply,
      toCochains₁_ofCochains₁]
  · rintro ⟨b, hb⟩
    exact ⟨ofCochains₀ P U b, by rw [d_ofCochains₀, hb]; rfl⟩

/-- Two cocycles have the same class if and only if they differ by the differential of a
zero-cochain. -/
theorem toHomology_eq_iff (c c' : cocycles₁ P U) :
    toHomology P U c = toHomology P U c' ↔
      ∃ b, d₀₁ P U b = (c : ∀ i j, P.obj (op (U i ⊓ U j))) - c' := by
  rw [← sub_eq_zero, ← map_sub, toHomology_eq_zero_iff, Submodule.coe_sub]

/-! ### Naturality -/

section ChainMap

variable {P U} {Q : (Opens X)ᵒᵖ ⥤ ModuleCat.{max w v} R} {κ : Type w} {V : κ → Opens X}

end ChainMap

section Refinement

variable {P U} {κ : Type w} {V : κ → Opens X}
  (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U)

end Refinement

section Presheaf

variable {P} {Q : (Opens X)ᵒᵖ ⥤ ModuleCat.{max w v} R} (α : P ⟶ Q)

end Presheaf

/-! ### Checks -/

end Comparison

end TauCeti.Topology.CechOne
