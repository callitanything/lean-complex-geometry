/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Complex/StructureSheaf/LineBundle/Cech.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Topology.Sheaves.Cech.Colimit

/-!
# Čech cohomology of the sheaf of holomorphic sections of a vector bundle

Let `V` be a complex vector bundle with model fibre `F` over a complex manifold `X`. This file
takes the cover-colimit Čech cohomology `Hⁿ(X, 𝒪(V))` of its sheaf of holomorphic sections
`TauCeti.holomorphicSectionSheaf I F V`, with complex vector space coefficients. For `F = ℂ` and
holomorphic coordinate changes this is the Čech cohomology `Hⁿ(X, 𝒪(L))` of a holomorphic line
bundle `L` (Forster, *Lectures on Riemann Surfaces*, §29), the cohomology of line bundles on
compact Riemann surfaces.

Since `TauCeti.holomorphicSectionCechCohomology` is an abbreviation for the cover-colimit Čech
cohomology functor `Topology.cechCohomology` applied to this sheaf, its functoriality in morphisms
of sheaves of holomorphic sections, and in particular its invariance under the sheaf-level
isomorphism `TauCeti.holomorphicSectionSheaf.isoOfLinearEquiv` induced by an isomorphism of
holomorphic bundles, is that of the functor; for the vanishing of cohomology it is
`TauCeti.holomorphicSectionCechCohomology.isZero_iff_of_continuousLinearEquiv`. Likewise its degree
zero identification with global holomorphic sections is `Topology.cechCohomologyZeroIso` applied to
`TauCeti.holomorphicSectionSheaf I F V`. This file adds the results specific to these sheaves: the
trivial line bundle has the cohomology of the holomorphic structure sheaf, and the cohomology of a
direct sum is the direct sum of the cohomologies. No hypothesis is made on `X` beyond its charted
space structure, except for the dimension count of global sections of the trivial bundle, which
needs `X` to be a nonempty compact connected complex manifold without boundary
(`IsManifold I 1 X`, `I.Boundaryless`).

## Main definitions

* `TauCeti.holomorphicSectionCechCohomology I F V n`: the degree `n` Čech cohomology of the sheaf
  of holomorphic sections of `V`.
* `TauCeti.holomorphicSectionCechCohomology.trivialIso`: the cohomology of the trivial line bundle
  is the cohomology of the holomorphic structure sheaf.
* `TauCeti.holomorphicSectionCechCohomology.prodIso`: the cohomology of a direct sum `V₁ ×ᵇ V₂` is
  the biproduct of the two cohomologies, and `prodLinearEquiv` the product of vector spaces.

## Main results

* `TauCeti.holomorphicSectionCechCohomology.isZero_iff_of_continuousLinearEquiv`: isomorphic
  holomorphic vector bundles have the same vanishing of Čech cohomology in every degree.
* `TauCeti.holomorphicSectionCechCohomology.finrank_trivial_zero`: on a nonempty compact connected
  complex manifold the trivial line bundle has a one-dimensional `H⁰`.
* `TauCeti.holomorphicSectionCechCohomology.finrank_prod`: dimensions of finite-dimensional
  cohomologies add over direct sums. Finite direct sums are iterated binary ones.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §§12, 29.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : X → Type) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]

/-- The degree `n` Čech cohomology `Hⁿ(X, 𝒪(V))` of the sheaf of holomorphic sections of the
vector bundle `V`: the colimit over point-neighborhood covers of `X` of the Čech cohomologies of
the covers, as a complex vector space. For a holomorphic line bundle `L` this is `Hⁿ(X, 𝒪(L))`. -/
abbrev holomorphicSectionCechCohomology (n : ℕ) : ModuleCat.{0} ℂ :=
  (Topology.cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj
    (holomorphicSectionSheaf I F V).obj

namespace holomorphicSectionCechCohomology

variable {I}
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  {V₁ : X → Type} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℂ (V₁ x)] [VectorBundle ℂ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  {V₂ : X → Type} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℂ (V₂ x)] [VectorBundle ℂ F₂ V₂]

/-! ### The trivial line bundle -/

section Trivial

variable (I X)

/-- The Čech cohomology of the trivial line bundle `X × ℂ` is the Čech cohomology of the
holomorphic structure sheaf `TauCeti.holomorphicStructureSheafModules`. -/
def trivialIso (n : ℕ) :
    holomorphicSectionCechCohomology I ℂ (Trivial X ℂ) n ≅
      (Topology.cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj
        (holomorphicStructureSheafModules I X).obj :=
  (Topology.cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).mapIso
    ((sheafToPresheaf _ _).mapIso (holomorphicSectionSheaf.trivialIso I X))

end Trivial

/-! ### Direct sums -/

section Prod

variable (I F₁ V₁ F₂ V₂)

variable {I F₁ V₁ F₂ V₂}

end Prod

end holomorphicSectionCechCohomology

end TauCeti
