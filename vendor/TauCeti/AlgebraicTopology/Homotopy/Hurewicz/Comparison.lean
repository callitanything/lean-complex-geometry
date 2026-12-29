/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Homotopy/Hurewicz/Comparison.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Isomorphism
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# The cubical Hurewicz equivalence in singular homology

For an `(n + 1)`-connected pointed space, the cubical Hurewicz homomorphism in degree `n + 2`
is an additive equivalence.  The natural chain-homotopy equivalence between simplicial and
normalized cubical singular chains transports this to an equivalence with ordinary singular
homology (`HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv` in `Type 0`, and
`HomotopyGroup.cubicalHurewiczSingularHomologyUliftAddEquiv` in an arbitrary universe `u` through
`TopCat.singularHomologyUliftAddEquiv`).

The resulting equivalences are natural in based maps; so is the transported cubical Hurewicz map
itself, with no connectivity hypothesis
(`HomotopyGroup.singularCubicalHomologyIso_inv_cubicalHurewiczHom_naturality`).  They supply the
degree-`n + 2` singular homology isomorphism, while
`TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup`,
`TauCeti.isZero_singularHomologyFunctor_ulift_of_subsingleton_homotopyGroup`,
`TauCeti.isZero_reducedSingularHomologyFunctor_of_subsingleton_homotopyGroup`, and
`TauCeti.isZero_reducedSingularHomologyFunctor_ulift_of_subsingleton_homotopyGroup` supply the
lower-degree singular and reduced homology vanishing in every universe.  The comparison here
retains the cubical Hurewicz map as its forward description.  The independently defined
relative-fundamental-class map `HomotopyGroup.hurewiczHom` agrees with it up to a universal sign
(`HomotopyGroup.exists_hurewicz_eq_units_smul_cubicalHurewicz`,
`HomotopyGroup.exists_hurewicz_ulift_eq_units_smul_cubicalHurewicz`), which gives the Hurewicz
theorem for `hurewiczHom` (`HomotopyGroup.hurewiczAddEquiv`,
`HomotopyGroup.hurewiczUliftAddEquiv`).

The inductive Hurewicz criteria
`TauCeti.subsingleton_homotopyGroup_of_isZero_homology_singularChains`,
`TauCeti.subsingleton_homotopyGroup_of_isZero_singularHomologyFunctor_ulift_of_le`, and
`TauCeti.subsingleton_homotopyGroup_of_isZero_singularHomologyFunctor_ulift` show that a simply
connected space in any universe whose integral singular homology vanishes in degrees at least two
(up to `k`, or in every degree) has trivial homotopy groups in that range.

## References

* S. Eilenberg, *Singular homology theory*, Ann. of Math. (2) 45 (1944), 407--447.
* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters II and VII.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 4.32.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped Topology Topology.Homotopy

universe u v w

namespace HomotopyGroup

open TauCeti

section Small

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y} {n : ℕ}

/-- **The cubical Hurewicz equivalence with ordinary singular homology.** If
`πₖ(X, x)` is trivial for every `k < n + 2`, then `πₙ₊₂(X, x)` is additively equivalent to
degree-`n + 2` singular homology with integer coefficients.  Its forward map is the cubical
Hurewicz homomorphism followed by the inverse cubical--simplicial homology comparison. -/
def cubicalHurewiczSingularHomologyAddEquiv
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x)) :
    Additive (HomotopyGroup (Fin (n + 2)) X x) ≃+
      ((singularChains ℤ).obj (TopCat.of X)).homology (n + 2) :=
  (cubicalHurewiczAddEquiv hX).trans
    (singularCubicalHomologyIso ℤ (TopCat.of X) (n + 2)).symm.toLinearEquiv.toAddEquiv

/-- The cubical Hurewicz equivalence with singular homology sends a homotopy class to its
cubical Hurewicz class, transported through the inverse cubical--simplicial comparison. -/
@[simp]
theorem cubicalHurewiczSingularHomologyAddEquiv_apply
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (a : Additive (HomotopyGroup (Fin (n + 2)) X x)) :
    cubicalHurewiczSingularHomologyAddEquiv hX a =
      (singularCubicalHomologyIso ℤ (TopCat.of X) (n + 2)).inv
        (cubicalHurewiczHom ℤ (n + 1) a) := by
  rw [cubicalHurewiczSingularHomologyAddEquiv, AddEquiv.trans_apply,
    cubicalHurewiczAddEquiv_apply]
  rfl

end Small

/-- The cubical Hurewicz class, transported to singular homology through the inverse
cubical--simplicial comparison, is natural in based maps, for coefficients in any ring `k` in the
same universe as the spaces. No connectivity hypothesis is needed. -/
theorem singularCubicalHomologyIso_inv_cubicalHurewiczHom_naturality {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {n : ℕ} (k : Type u) [Ring k]
    (f : C(X, Y)) (hf : f x = y) (a : Additive (HomotopyGroup (Fin (n + 1)) X x)) :
    HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) (n + 1)
        ((singularCubicalHomologyIso k (TopCat.of X) (n + 1)).inv (cubicalHurewiczHom k n a)) =
      (singularCubicalHomologyIso k (TopCat.of Y) (n + 1)).inv
        (cubicalHurewiczHom k n (Additive.ofMul (HomotopyGroup.map f hf a.toMul))) := by
  have hcomp :
      (singularCubicalHomologyIso k (TopCat.of X) (n + 1)).inv ≫
          HomologicalComplex.homologyMap ((singularChains k).map (TopCat.ofHom f)) (n + 1) =
        HomologicalComplex.homologyMap
            ((normalizedCubicalChainComplex k).map (TopCat.ofHom f)) (n + 1) ≫
          (singularCubicalHomologyIso k (TopCat.of Y) (n + 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact singularCubicalHomologyIso_hom_naturality (k := k) (TopCat.ofHom f) (n + 1)
  rw [← ModuleCat.comp_apply, hcomp, ModuleCat.comp_apply,
    cubicalHurewiczHom_apply, cubicalHurewiczHom_apply]
  exact congrArg (singularCubicalHomologyIso k (TopCat.of Y) (n + 1)).inv.hom
    (cubicalHurewicz_map k n f hf a.toMul).symm

section Universe

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {n : ℕ}

end Universe

end HomotopyGroup

namespace TauCeti

open HomotopyGroup

end TauCeti
