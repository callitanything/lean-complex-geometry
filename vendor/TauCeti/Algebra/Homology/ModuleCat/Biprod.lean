/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/ModuleCat/Biprod.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Dimension.Prod

/-!
# Biproducts of complexes of modules

A short complex `K ⟶ L₁ ⊞ L₂ ⟶ N` of homological complexes of modules whose maps are
`biprod.lift a₁ a₂` and `biprod.desc b₁ b₂` is short exact as soon as, in each degree and under
given identifications of the terms with modules, the linear maps `(a₁, a₂) : K → L₁ × L₂` and
`b₁ + b₂ : L₁ × L₂ → N` form a short exact sequence of modules
(`HomologicalComplex.moduleCat_shortExact_biprod`). Mayer–Vietoris sequences have this shape.

The comparison uses `ModuleCat.inl_comp_biprodIsoProd_hom` and
`ModuleCat.inr_comp_biprodIsoProd_hom` from `TauCeti.Algebra.Category.ModuleCat.Biproducts`:
under Mathlib's identification `ModuleCat.biprodIsoProd` of the biproduct of two modules with
their product, the biproduct inclusions are `LinearMap.inl` and `LinearMap.inr`. Along the same
identification, bases of `K.X i` and `L.X i` give the basis `HomologicalComplex.biprodXBasis` of
`(K ⊞ L).X i`, and bases of `K.homology i` and `L.homology i` give the basis
`HomologicalComplex.biprodHomologyBasis` of `(K ⊞ L).homology i`, made of their images under the
two biproduct inclusions; this is how a direct sum of based complexes is based on chains and on
homology. For complexes of vector spaces with finite-dimensional terms, the ranks of the
differentials of `K ⊞ L` are the sums of those of `K` and `L`
(`HomologicalComplex.finrank_range_biprod_d`).

On elements, `biprod.lift` and `biprod.desc` act componentwise
(`HomologicalComplex.biprod_desc_f_apply`, `HomologicalComplex.biprod_lift_f_apply`), and an
element of a term of `K₁ ⊞ K₂` is the sum of the inclusions of its two components
(`HomologicalComplex.biprod_inl_fst_add_inr_snd_f_apply`); this is how elements of the middle
term of a Mayer–Vietoris sequence are handled.

Along `ModuleCat.biprodIsoProd`, exactness of a short complex of modules through a biproduct
`A ⊞ B`, with maps `biprod.lift f₁ f₂` into or `biprod.desc g₁ g₂` out of it, is exactness
(`Function.Exact`) of the pair map `f₁.hom.prod f₂.hom` into or the sum map
`g₁.hom.coprod g₂.hom` out of the product module `A × B`
(`CategoryTheory.ShortComplex.moduleCat_exact_biprod_lift_desc_iff`,
`CategoryTheory.ShortComplex.moduleCat_exact_biprod_lift_iff`,
`CategoryTheory.ShortComplex.moduleCat_exact_biprod_desc_iff`). This turns the homology sequences
of `TauCeti.Algebra.Homology.HomologySequenceBiprod`, such as the Mayer–Vietoris sequences, into
exact sequences of linear maps through `A × B`.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Section 1.3.
-/

public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R] {X A B Z Y : ModuleCat.{v} R}

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K L₁ L₂ N : HomologicalComplex (ModuleCat.{v} R) c}
  {K' L₁' L₂' N' : ι → Type v} [∀ i, AddCommGroup (K' i)] [∀ i, Module R (K' i)]
  [∀ i, AddCommGroup (L₁' i)] [∀ i, Module R (L₁' i)] [∀ i, AddCommGroup (L₂' i)]
  [∀ i, Module R (L₂' i)] [∀ i, AddCommGroup (N' i)] [∀ i, Module R (N' i)]

section Basis

variable {L : HomologicalComplex (ModuleCat.{v} R) c} {i : ι} {κ σ : Type*}

variable (b : Module.Basis κ R (K.X i)) (b' : Module.Basis σ R (L.X i))

section HomologyBasis

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

end HomologyBasis

end Basis

/-! ### Ranks of the differentials of a biproduct -/

section Finrank

variable {F : Type*} [DivisionRing F] {K L : HomologicalComplex (ModuleCat.{v} F) c}

end Finrank

/-! ### Elements of biproducts of complexes of modules -/

section Elements

variable {K₁ K₂ : HomologicalComplex (ModuleCat.{v} R) c} (φ₁ : K₁ ⟶ K) (φ₂ : K₂ ⟶ K)
  (ψ₁ : K ⟶ K₁) (ψ₂ : K ⟶ K₂) (i : ι)

/-- `biprod.lift ψ₁ ψ₂` sends an element `x` of a term of `K` to the sum of the inclusions of its
two images. -/
theorem biprod_lift_f_apply (x : K.X i) :
    ((biprod.lift ψ₁ ψ₂).f i).hom x =
      ((biprod.inl : K₁ ⟶ K₁ ⊞ K₂).f i).hom ((ψ₁.f i).hom x) +
        ((biprod.inr : K₂ ⟶ K₁ ⊞ K₂).f i).hom ((ψ₂.f i).hom x) := by
  simp [biprod.lift_eq]

variable {i}

end Elements

end HomologicalComplex
