/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cohomology/MayerVietoris/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# The Mayer–Vietoris sequence in singular cohomology

Let `U` and `V` be open subsets of a topological space `X` with `U ∪ V = X`, let `R` and `M` be
objects of a `k`-linear abelian category with coproducts, and write `Hⁿ(-)` for singular
cohomology `Hⁿ(-; R, M)`, the cohomology of `Hom(C(-; R), M)`. This file constructs the
Mayer–Vietoris long exact sequence
`⋯ ⟶ Hⁿ(X) ⟶ Hⁿ(U) ⊞ Hⁿ(V) ⟶ Hⁿ(U ∩ V) ⟶ Hⁿ⁺¹(X) ⟶ ⋯`,
whose first map is `(j_U^*, j_V^*)` and whose second map is `i_U^* - i_V^*`, the `i` and `j`
being the inclusions. These are the maps dual to the maps `j_U + j_V` and `(i_U, -i_V)` of the
Mayer–Vietoris sequence in singular homology. The connecting morphism is natural in maps of
covered spaces.

The construction dualizes the one in homology. For a pushout square of simplicial sets
```
     t
 X₁  ⟶  X₂
l|       |r
 v       v
 X₃  ⟶  X₄
     b
```
whose top map is a monomorphism, the Mayer–Vietoris short exact sequence of chain complexes is
split in each degree, so applying `Hom(-, M)` keeps it short exact
(`SSet.shortExact_mayerVietorisCochainShortComplex`). Its cohomology sequence is a long exact
sequence `⋯ ⟶ Hⁿ(X₄) ⟶ Hⁿ(X₂) ⊞ Hⁿ(X₃) ⟶ Hⁿ(X₁) ⟶ Hⁿ⁺¹(X₄) ⟶ ⋯`, natural in maps of pushout
squares. For the singular simplicial sets of `U ∩ V`, `U`, `V` and the subcomplex of singular
simplices of `X` lying in `U` or in `V`, the small-chain theorem identifies the cohomology of that
subcomplex with the singular cohomology of `X` (`TauCeti.smallSingularCohomologyIso`).

## Main definitions and results

* `SSet.shortExact_mayerVietorisCochainShortComplex`: the cochain Mayer–Vietoris sequence of a
  pushout square of simplicial sets is short exact.
* `SSet.mayerVietorisCochainToBiprod`, `SSet.mayerVietorisCochainFromBiprod` and
  `SSet.mayerVietorisCochainδ`: the maps of its long exact cohomology sequence, exact by
  `SSet.mayerVietorisCochain_exact₁`, `SSet.mayerVietorisCochain_exact₂` and
  `SSet.mayerVietorisCochain_exact₃`, with connecting morphism natural in maps of pushout squares
  (`SSet.mayerVietorisCochainδ_naturality`) and depending only on the maps of the square
  (`SSet.mayerVietorisCochainδ_congr`); the other two maps are natural as well
  (`SSet.mayerVietorisCochainToBiprod_naturality`,
  `SSet.mayerVietorisCochainFromBiprod_naturality`).
* `TauCeti.smallSingularCohomologyIso`: restricting cochains to the chains subordinate to an open
  cover is an isomorphism on cohomology, natural in maps of covered spaces
  (`TauCeti.smallSingularCohomologyIso_naturality`); equivalently, that restriction is a
  quasi-isomorphism (`TauCeti.quasiIso_cochainComplexMap_smallSingularSubcomplex_ι`).
* `TopCat.singularCohomologyMayerVietorisToBiprod` and
  `TopCat.singularCohomologyMayerVietorisFromBiprod`: the maps `Hⁿ(X) ⟶ Hⁿ(U) ⊞ Hⁿ(V)` and
  `Hⁿ(U) ⊞ Hⁿ(V) ⟶ Hⁿ(U ∩ V)`.
* `TopCat.singularCohomologyMayerVietorisδ`: the connecting morphism `Hⁿ(U ∩ V) ⟶ Hᵐ(X)`,
  `n + 1 = m`, characterized by `TopCat.singularCohomologyMayerVietorisδ_comp_homologyMap`.
* `TopCat.singularCohomologyMayerVietoris_exact₁`, `TopCat.singularCohomologyMayerVietoris_exact₂`,
  `TopCat.singularCohomologyMayerVietoris_exact₃`: exactness at `Hᵐ(X)`, at `Hⁿ(U) ⊞ Hⁿ(V)` and at
  `Hⁿ(U ∩ V)`.
* `TopCat.mono_singularCohomologyMayerVietorisToBiprod_zero`: injectivity at the degree-zero
  endpoint.
* `TopCat.singularCohomologyMayerVietorisδ_naturality`: naturality of the connecting morphism.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, the Mayer–Vietoris sequences in cohomology.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TauCeti.ChainComplex

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)
  {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

/-! ### The long exact sequence of a pushout square -/

variable {Y₁ Y₂ Y₃ Y₄ : SSet.{w}} {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄}
  (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (φ₃ : X₃ ⟶ Y₃) (φ₄ : X₄ ⟶ Y₄)

variable (sq : IsPushout t l r b) [Mono t]

end SSet

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)
  {X : TopCat.{w}} {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
  (hcov : ⋃ i, U i = Set.univ)

include hU hcov in
/-- Restricting singular cochains to the chains subordinate to an open cover is a
quasi-isomorphism, since the inclusion of those chains is a chain homotopy equivalence. -/
theorem quasiIso_cochainComplexMap_smallSingularSubcomplex_ι :
    QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M)
      (X.smallSingularSubcomplex U).ι) := by
  have := ((smallSingularChainHomotopyEquiv R U hU hcov).linearYonedaFunctorMap k M).quasiIso_hom
  rwa [HomotopyEquiv.linearYonedaFunctorMap_hom, smallSingularChainHomotopyEquiv_hom] at this

end TauCeti

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C) {X : TopCat.{w}}

section Maps

variable (U V : Set X)

end Maps

/-! ### The long exact sequence of an open cover by two sets -/

section Sequence

variable {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

variable {Y : TopCat.{w}} {U' V' : Set Y} (hU' : IsOpen U') (hV' : IsOpen V')
  (hUV' : U' ∪ V' = Set.univ) (f : X ⟶ Y) (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V')

end Sequence

end TopCat
