/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/ModuleChains/HomologyCross.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.CrossProduct
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-!
# The bilinear cross product with coefficients in a commutative ring

The singular homology cross product lands in homology with coefficients in `k ⊗ k`.
Identifying these coefficients with `k` by multiplication gives a bilinear map on the
homology of the singular chain complexes with coefficients in `k`. This form of the API
lets one use linearity to track multiplicities of parametrized products of cycles.

The construction uses `TopCat.singularHomologyCross` and its naturality, without choosing
cycle representatives or another shuffle map. Its graded commutativity
(`TopCat.singularHomologyCross_comp_map_leftUnitor_comp_map_braiding`) reads: the swap
`A × B → B × A` sends `a × b` to `(-1)^(p q) b × a`
(`TopCat.singularHomologyMap_prodSwap_singularHomologyCrossBilinear`).

The projections of `X × Y` kill cross products with a class of positive degree in the other
factor: `pr₂_* (a × b) = 0` when `a` has positive degree
(`TopCat.singularHomologyMap_snd_singularHomologyCrossBilinear_eq_zero`), and
`pr₁_* (a × b) = 0` when `b` has positive degree
(`TopCat.singularHomologyMap_fst_singularHomologyCrossBilinear_eq_zero`). The projection factors
through the product with a point, whose homology vanishes in positive degrees. For instance,
every class of `H₂(S¹ × Y; k)` in the image of `[S¹] × H₁(Y; k)` maps to zero in `H₂(Y; k)`, so
every class pulled back from `Y` along the projection vanishes on it.

In bidegree `(1, 1)` the cross product is computed on cycles by the shuffle product. For singular
`1`-simplices `x` of `A` and `y` of `B`, the shuffle product
`(s₁ x, s₀ y) - (s₀ x, s₁ y)` (`TopCat.shuffleChainOneOne`) is a cycle when the chains of `x` and
`y` are (`TopCat.singularChains_d_shuffleChainOneOne`), and the cross product of the classes of
`x` and `y` is its class (`TopCat.singularHomologyCrossBilinear_homologyπ_one_one`). This is the
explicit cycle on which integrals over a product of two loops are computed.

For arbitrary module coefficients `R` and `S`, the cross product
`Hᵢ(X; R) ⊗ Hⱼ(Y; S) ⟶ Hₙ(X × Y; R ⊗ S)` is natural for maps of both factors on pure tensors,
`(f × g)_*(α × β) = f_* α × g_* β` (`TauCeti.homologyMap_prodMap_singularHomologyCross_tmul`),
and additive in the second factor (`TauCeti.singularHomologyCross_tmul_sub`).

The cross product `a × r[y]` with the class of a point `y` weighted by `r` is `r` times the image of
`a` under the inclusion `x ↦ (x, y)`
(`TopCat.singularHomologyCrossBilinear_singularHomology₀Section`).

## References

* A. Hatcher, *Algebraic Topology*, Section 3.B (the homology cross product).
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti

universe w

namespace TopCat

open TensorProduct

variable (k : Type w) [CommRing k] (X Y : TopCat.{w})

/-- The cross product with coefficients in a commutative ring, as a bilinear map. The
coefficient identification `k ⊗ k ≅ k` is the left unitor, so it multiplies coefficients. -/
def singularHomologyCrossBilinear (p q n : ℕ) (h : p + q = n) :
    ((singularChains k).obj X).homology p →ₗ[k]
      ((singularChains k).obj Y).homology q →ₗ[k]
        ((singularChains k).obj (of (X × Y))).homology n :=
  TensorProduct.curry (singularHomologyCross X Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) p q n h ≫
    ((singularHomologyFunctor (ModuleCat.{w} k) n).map (λ_ (𝟙_ _)).hom).app (X ⊗ Y)).hom

/-- The bilinear cross product is the categorical cross product followed by the coefficient
identification `k ⊗ k ≅ k`. -/
theorem singularHomologyCrossBilinear_apply (p q n : ℕ) (h : p + q = n)
    (a : ((singularChains k).obj X).homology p)
    (b : ((singularChains k).obj Y).homology q) :
    singularHomologyCrossBilinear k X Y p q n h a b =
      ((singularHomologyFunctor (ModuleCat.{w} k) n).map (λ_ (𝟙_ _)).hom).app (X ⊗ Y)
        (singularHomologyCross X Y (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) p q n h (a ⊗ₜ b)) := (rfl)

variable {X Y} {X' Y' : TopCat.{w}}

/-! ### The cross product of two classes of degree one -/

section OneOne

open HomologicalComplex
open scoped Simplicial

variable {k} {A B : Type w} [TopologicalSpace A] [TopologicalSpace B]

end OneOne

end TopCat

namespace TauCeti

section ModuleCoefficients

variable {k : Type w} [CommRing k] (R S : ModuleCat.{w} k) {Y : Type w} [TopologicalSpace Y]

end ModuleCoefficients

end TauCeti
