/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/Monoidal/Homology/Kunneth/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.Algebra.Category.ModuleCat.AB
public import Mathlib.RingTheory.Flat.CategoryTheory
public import TauCeti.Algebra.Homology.Monoidal.Homology.Connecting
public import TauCeti.Algebra.Homology.Monoidal.Homology.Cross
public import TauCeti.CategoryTheory.GradedObject.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.SetTheory.Cardinal.Finite
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Homology.Split
public import TauCeti.CategoryTheory.Exact.KernelCokernelPair

/-!
# The Künneth map on the homology of a tensor product of complexes

Let `K` and `L` be homological complexes in a preadditive monoidal category `C`, with a shape
`c` carrying tensor signs.  The cross products `Hₚ(K) ⊗ H_q(L) ⟶ Hₙ(K ⊗ L)` for `p + q = n`
(`HomologicalComplex.homologyCross`) assemble into the **Künneth map**

`⨁_{p + q = n} Hₚ(K) ⊗ H_q(L) ⟶ Hₙ(K ⊗ L)`,

whose source is the degree `n` part of the tensor product of the graded objects `H(K)` and `H(L)`.
It is natural in both complexes.  The Künneth theorem for chain complexes of vector spaces over a
field asserts that it is an isomorphism.  This file proves the two formal steps of that theorem
which hold in any such category:

* when `K` and `L` have zero differentials, the Künneth map is an isomorphism, since then each
  homology object is the corresponding term of the complex and `Hₙ(K ⊗ L)` is the coproduct of
  the `K.X p ⊗ L.X q` with `p + q = n`;
* the Künneth map of `K` and `L` is an isomorphism exactly when that of homotopy equivalent
  complexes `K'` and `L'` is, because homotopy equivalences induce isomorphisms on homology and
  their tensor product is again a homotopy equivalence (`HomotopyEquiv.mapBifunctor`).

Combining the two, the Künneth map is an isomorphism whenever `K` and `L` are homotopy equivalent
to complexes with zero differential.  A complex of modules is of this kind when its cycles split
off its terms and its homology splits off its cycles
(`HomologicalComplex.exists_homotopyEquiv_d_eq_zero`).  Every complex of semisimple modules, in
particular every complex of vector spaces over a field, satisfies this, which gives the
**Künneth theorem over a field**.  So does a complex whose cycles split off and whose homology is
projective.  In particular, a complex of free modules over a principal ideal domain with free
homology is of this kind, since its cycles split off
(`HomologicalComplex.isSplitMono_iCycles_of_isPrincipalIdealRing`).

When only the cycles of `K` and `L` split off, as for complexes of free modules over a principal
ideal domain, the Künneth map is still a split monomorphism
(`HomologicalComplex.isSplitMono_homologyKunneth`): by naturality it is split by the map induced
by the projections onto the complexes of homology objects, which induce isomorphisms on homology
(`HomologicalComplex.isIso_homologyMap_toHomologyComplex`).  This retraction need not be natural.

When only one factor has zero differentials, the Künneth map is still an isomorphism provided that
factor has flat terms (`HomologicalComplex.isIso_homologyKunneth_of_d_eq_zero_of_flat`), here
for chain complexes of modules indexed by any additive right cancellative monoid `I` carrying
tensor signs, such as `ℕ`, and an arbitrary second factor `L`.  Since the terms of `K` are flat,
tensoring with `K` preserves the short exact sequence `0 ⟶ Z(L) ⟶ L ⟶ L / Z(L) ⟶ 0` of
`HomologicalComplex.cyclesComplexShortComplex`, whose outer terms have zero differentials.  By
`HomologicalComplex.homologyCross_comp_δ`, the connecting morphisms of the tensored sequence are,
up to sign, the tensor products of the flat modules `Kₚ` with the connecting morphisms of the
cycle sequence of `L`, which are monomorphisms.  The long exact homology sequence therefore
identifies `Hₙ(K ⊗ L)` with a cokernel, which is `⨁ Kₚ ⊗ H_q(L)` by right exactness.  The same
argument, tensoring the cycle sequence of `K` on the right with `L` and using
`HomologicalComplex.homologyCross_comp_δ_right`, gives the theorem when the second factor has zero
differentials and flat terms, for indices which in addition commute
(`HomologicalComplex.isIso_homologyKunneth_of_d_eq_zero_of_flat_right`).

When the Künneth map is an isomorphism and the homology modules are free, the ranks of the homology
of `K ⊗ L` follow from the ranks of the degree `n` part of a tensor product of graded modules
(`CategoryTheory.GradedObject.Monoidal.rank_tensorObj`, and
`CategoryTheory.GradedObject.Monoidal.finrank_tensorObj` for finite ranks):
`rank Hₙ(K ⊗ L) = ∑_{p + q = n} rank Hₚ(K) · rank H_q(L)`.

## Main definitions and results

* `HomologicalComplex.homologyKunneth`: the Künneth map, characterized on summands by
  `HomologicalComplex.ι_homologyKunneth`.
* `HomologicalComplex.homologyKunneth_naturality`: naturality in both complexes.
* `HomologicalComplex.isIso_homologyKunneth_of_d_eq_zero`: the Künneth map is an isomorphism
  for complexes with zero differentials.
* `HomologicalComplex.isIso_homologyKunneth_iff_of_homotopyEquiv`: invariance of this property
  under homotopy equivalences.
* `HomologicalComplex.isIso_homologyKunneth_of_homotopyEquiv_of_d_eq_zero`: the Künneth map is
  an isomorphism for complexes homotopy equivalent to complexes with zero differentials.
* `HomologicalComplex.isIso_homologyKunneth_of_isSplitMono_of_isSplitEpi`: the Künneth theorem
  for complexes of modules over a commutative ring whose cycles and homology split off, for
  instance complexes of vector spaces over a field.
* `HomologicalComplex.isSplitMono_homologyKunneth`: the Künneth map is a split monomorphism for
  complexes of modules whose cycles split off.
* `HomologicalComplex.isIso_homologyKunneth_of_d_eq_zero_of_flat` and
  `HomologicalComplex.isIso_homologyKunneth_of_d_eq_zero_of_flat_right`: the Künneth theorem when
  the first, respectively the second, complex of modules has zero differentials and flat terms.
* `CategoryTheory.GradedObject.Monoidal.rank_tensorObj`: the rank of the degree `n` part of the
  tensor product of graded modules that are free in each degree.
* `CategoryTheory.GradedObject.Monoidal.finrank_tensorObj`: the same for `Module.finrank`, when the
  graded modules are moreover of finite rank in each degree.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Section 3.6, the Künneth formula, and the
  proof of Theorem 3.6.3 for the cycle sequence argument.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

section Kunneth

variable (K L : HomologicalComplex C c) [HasTensor K L] (n : I)
  [∀ p, K.HasHomology p] [∀ q, L.HasHomology q] [(tensorObj K L).HasHomology n]
  [∀ p, PreservesColimitsOfShape WalkingParallelPair (tensorLeft (K.homology p))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.cycles q))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.X (c.prev q)))]
  [GradedObject.HasTensor (fun p ↦ K.homology p) (fun q ↦ L.homology q)]

/-- **The Künneth map** `⨁_{p + q = n} Hₚ(K) ⊗ H_q(L) ⟶ Hₙ(K ⊗ L)`, whose restriction to the
summand `Hₚ(K) ⊗ H_q(L)` is the cross product `HomologicalComplex.homologyCross`. -/
def homologyKunneth :
    GradedObject.Monoidal.tensorObj (fun p ↦ K.homology p) (fun q ↦ L.homology q) n ⟶
      (tensorObj K L).homology n :=
  GradedObject.Monoidal.tensorObjDesc fun p q h ↦ homologyCross K L p q n h

/-- The Künneth map restricts to the cross product on each summand. -/
@[reassoc (attr := simp)]
lemma ι_homologyKunneth (p q : I) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ K.homology p) (fun q ↦ L.homology q) p q n h ≫
      homologyKunneth K L n = homologyCross K L p q n h :=
  GradedObject.Monoidal.ι_tensorObjDesc _ _ _ _

end Kunneth

section Naturality

variable {K L K' L' : HomologicalComplex C c} [HasTensor K L] [HasTensor K' L']
  (φ : K ⟶ K') (ψ : L ⟶ L') (n : I)
  [∀ p, K.HasHomology p] [∀ q, L.HasHomology q] [(tensorObj K L).HasHomology n]
  [∀ p, PreservesColimitsOfShape WalkingParallelPair (tensorLeft (K.homology p))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.cycles q))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.X (c.prev q)))]
  [GradedObject.HasTensor (fun p ↦ K.homology p) (fun q ↦ L.homology q)]
  [∀ p, K'.HasHomology p] [∀ q, L'.HasHomology q] [(tensorObj K' L').HasHomology n]
  [∀ p, PreservesColimitsOfShape WalkingParallelPair (tensorLeft (K'.homology p))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair (tensorRight (L'.cycles q))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair (tensorRight (L'.X (c.prev q)))]
  [GradedObject.HasTensor (fun p ↦ K'.homology p) (fun q ↦ L'.homology q)]

/-- **Naturality of the Künneth map** in both complexes. -/
@[reassoc]
lemma homologyKunneth_naturality :
    GradedObject.Monoidal.tensorHom (fun p ↦ homologyMap φ p) (fun q ↦ homologyMap ψ q) n ≫
        homologyKunneth K' L' n =
      homologyKunneth K L n ≫ homologyMap (tensorHom φ ψ) n := by
  ext p q h
  simp [homologyCross_naturality]

end Naturality

section ZeroDifferential

variable {K L : HomologicalComplex C c} [HasTensor K L]

variable (n : I)
  [∀ p, K.HasHomology p] [∀ q, L.HasHomology q] [(tensorObj K L).HasHomology n]
  [∀ p, PreservesColimitsOfShape WalkingParallelPair (tensorLeft (K.homology p))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.cycles q))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.X (c.prev q)))]
  [GradedObject.HasTensor (fun p ↦ K.homology p) (fun q ↦ L.homology q)]

end ZeroDifferential

section HomotopyEquiv

variable {K L K' L' : HomologicalComplex C c} [HasTensor K L] [HasTensor K' L'] (n : I)
  [∀ p, K.HasHomology p] [∀ q, L.HasHomology q] [(tensorObj K L).HasHomology n]
  [∀ p, PreservesColimitsOfShape WalkingParallelPair (tensorLeft (K.homology p))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.cycles q))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.X (c.prev q)))]
  [GradedObject.HasTensor (fun p ↦ K.homology p) (fun q ↦ L.homology q)]
  [∀ p, K'.HasHomology p] [∀ q, L'.HasHomology q]
  [∀ p, PreservesColimitsOfShape WalkingParallelPair (tensorLeft (K'.homology p))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair (tensorRight (L'.cycles q))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair (tensorRight (L'.X (c.prev q)))]
  [GradedObject.HasTensor (fun p ↦ K'.homology p) (fun q ↦ L'.homology q)]

end HomotopyEquiv

section Split

universe u

variable {R : Type u} [CommRing R] {I : Type*} [Small.{u} I] [AddMonoid I] {c : ComplexShape I}
  [c.TensorSigns] [DecidableEq I] (K L : HomologicalComplex (ModuleCat.{u} R) c) (n : I)
  [∀ i, IsSplitMono (K.iCycles i)] [∀ i, IsSplitEpi (K.homologyπ i)]
  [∀ i, IsSplitMono (L.iCycles i)] [∀ i, IsSplitEpi (L.homologyπ i)]

end Split

section SplitMono

universe u

variable {R : Type u} [CommRing R] {I : Type*} [Small.{u} I] [AddMonoid I] {c : ComplexShape I}
  [c.TensorSigns] [DecidableEq I] (K L : HomologicalComplex (ModuleCat.{u} R) c) (n : I)
  [∀ i, IsSplitMono (K.iCycles i)] [∀ i, IsSplitMono (L.iCycles i)]

end SplitMono

section EqToHom

universe u

variable {R : Type u} [CommRing R] {I : Type*} [Small.{u} I] [AddMonoid I] {c : ComplexShape I}
  [c.TensorSigns] [DecidableEq I] (K : HomologicalComplex (ModuleCat.{u} R) c)
  {L L' : HomologicalComplex (ModuleCat.{u} R) c}

end EqToHom

section EqToHomLeft

universe u

variable {R : Type u} [CommRing R] {I : Type*} [Small.{u} I] [AddMonoid I] {c : ComplexShape I}
  [c.TensorSigns] [DecidableEq I] {K K' : HomologicalComplex (ModuleCat.{u} R) c}
  (L : HomologicalComplex (ModuleCat.{u} R) c)

end EqToHomLeft

section FlatZeroDifferential

/-! ### One factor with zero differentials and flat terms -/

universe u

variable {R : Type u} [CommRing R] {I : Type*} [Small.{u} I] [AddRightCancelMonoid I] [One I]
  [(ComplexShape.down I).TensorSigns] [DecidableEq I] (K L : ChainComplex (ModuleCat.{u} R) I)

variable [∀ p, Module.Flat R (K.X p)]

variable (hK : ∀ i j, K.d i j = 0)
include hK

end FlatZeroDifferential

section FlatZeroDifferentialRight

/-! ### The second factor with zero differentials and flat terms -/

universe u

variable {R : Type u} [CommRing R] {I : Type*} [Small.{u} I] [AddCancelCommMonoid I] [One I]
  [(ComplexShape.down I).TensorSigns] [DecidableEq I] (K L : ChainComplex (ModuleCat.{u} R) I)

variable [∀ q, Module.Flat R (L.X q)]

variable (hL : ∀ i j, L.d i j = 0)
include hL

end FlatZeroDifferentialRight

section ModuleCatCross

/-! ### The cross product on classes of cycles of complexes of modules -/

universe u

open scoped TensorProduct

variable {R : Type u} [CommRing R] {I : Type*} [AddMonoid I] {c : ComplexShape I}
  [c.TensorSigns] [DecidableEq I] (K L : HomologicalComplex (ModuleCat.{u} R) c)
  {M : HomologicalComplex (ModuleCat.{u} R) c} [HasTensor K L] (p q n : I) (h : p + q = n)
  [K.HasHomology p] [L.HasHomology q] [(tensorObj K L).HasHomology n] [M.HasHomology n]
  [PreservesColimitsOfShape WalkingParallelPair (tensorLeft (K.homology p))]
  [PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair (tensorRight (L.X (c.prev q)))]

/-- Element-wise form of `HomologicalComplex.homologyπ_tensorHom_homologyCross`, followed by a
chain map `φ` out of the tensor product: `φ` sends the cross product of the classes of cycles `z`
and `w` to the class of the image under `φ` of the cycle `z ⊗ w`. -/
theorem moduleCat_homologyMap_homologyCross_tmul (φ : tensorObj K L ⟶ M) (z : K.cycles p)
    (w : L.cycles q) :
    (homologyMap φ n).hom
        ((homologyCross K L p q n h).hom (K.homologyπ p z ⊗ₜ L.homologyπ q w)) =
      M.homologyπ n ((cyclesMap φ n).hom ((cyclesCross K L p q n h).hom (z ⊗ₜ w))) := by
  have h' := congrArg (fun f ↦ f.hom (z ⊗ₜ w))
    (homologyπ_tensorHom_homologyCross_assoc K L p q n h (homologyMap φ n))
  rw [homologyπ_naturality] at h'
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at h'
  exact h'

end ModuleCatCross

end HomologicalComplex

namespace CategoryTheory.GradedObject.Monoidal

universe u v

variable {k : Type u} [CommRing k] {I : Type v} [AddMonoid I] [Finset.HasAntidiagonal I]
  (A B : GradedObject I (ModuleCat.{u} k)) [HasTensor A B]
  [∀ p, Module.Free k (A p)] [∀ q, Module.Free k (B q)]

variable [∀ p, Module.Finite k (A p)] [∀ q, Module.Finite k (B q)]

end CategoryTheory.GradedObject.Monoidal
