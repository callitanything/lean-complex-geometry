/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/Alternating/AlmostComplexType.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.LinearAlgebra.Alternating.Derivation
public import TauCeti.LinearAlgebra.End.Aeval
public import TauCeti.Topology.Algebra.Module.Alternating.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Curry
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Sort
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The `(p,q)` type of complex-valued alternating forms

Let `J` be a continuous real-linear endomorphism of a real topological vector space `V` with
`J² = -1`, and let `F` be a complex topological vector space. A continuous real alternating map
`ω : V [⋀^Fin k]→L[ℝ] F` is a complex-valued `k`-form on `V`, and it decomposes uniquely into
components of type `(p,q)`, `p + q = k`. This file develops that decomposition directly on the
real alternating carrier, without passing to the complexification of `V`.

Every endomorphism `J` of `V` acts on forms as a derivation,
`J.alternatingDerivation ω v = ∑ i, ω (update v i (J (v i)))`. On a form of type `(p,q)` it acts by
`(p - q) * I`, and since `p + q = k` this eigenvalue determines `(p,q)`; this is the definition of
`ContinuousAlternatingMap.IsOfType`. A one-form `α` has type `(1,0)` exactly when
`α (J v) = I • α v`, and type `(0,1)` exactly when `α (J v) = -I • α v`.

When `J² = -1`, every polynomial vanishing at the numbers `(p - q) * I` with `p + q = k`
annihilates the derivation on `k`-forms. Since these numbers are distinct, the corresponding
Lagrange basis polynomials, evaluated at the derivation, are the type projections
`ContinuousLinearMap.typeProjection J p q`. They are complementary idempotents whose ranges are the
forms of each type. Types and type projections are compatible with pullback along maps
intertwining the complex structures and with complex-linear coefficient maps, and conjugate-linear
coefficient maps such as complex conjugation exchange the types `(p,q)` and `(q,p)`.

A form of type `(0,k)` is conjugate-linear in each argument: applying `J` to one argument
multiplies its value by `-I`. On the coordinate space `ι → ℂ` such a form is therefore determined by
its values on increasing families of coordinate vectors, and the forms
`d(conj z_(e 0)) ∧ ⋯ ∧ d(conj z_(e (k - 1)))` (`ContinuousAlternatingMap.conjCoordForm`) are
dual to these families.

These fibrewise statements are the linear algebra behind the type decomposition of complex-valued
differential forms on an almost complex manifold.

## Main declarations

* `ContinuousLinearMap.alternatingDerivation`: an endomorphism of `V` acting as a derivation on
  alternating maps.
* `ContinuousLinearMap.alternatingDerivation_alternatingDerivation_sub`: the commutator of two
  derivations is the derivation of the commutator.
* `ContinuousAlternatingMap.IsOfType`: a `k`-form has type `(p,q)`.
* `ContinuousAlternatingMap.IsOfType.alternatingDerivation_alternatingDerivation_of_anticomm`:
  the derivation of an endomorphism anticommuting with `J` shifts the type of a form.
* `ContinuousLinearMap.aeval_alternatingDerivation_eq_zero`: the polynomial identity satisfied by
  the derivation of an endomorphism with `J² = -1`.
* `ContinuousLinearMap.typeProjection`: for `J² = -1`, the projection onto the forms of type
  `(p,q)`.
* `ContinuousLinearMap.typePolynomial`, `ContinuousLinearMap.typeProjection_eq_aeval`: the
  polynomial, independent of `J`, whose value at the derivation is the type projection.
* `ContinuousLinearMap.sum_typeProjection`: a form is the sum of its components of each type.
* `ContinuousLinearMap.typeProjection_alternatingDerivation`: the type projections commute with
  the derivation.
* `ContinuousLinearMap.isOfType_typeProjection`,
  `ContinuousAlternatingMap.IsOfType.typeProjection_self`: the projections land in, and fix, the
  forms of their type.
* `ContinuousLinearMap.typeProjection_eq_of_sum_eq`: uniqueness of the type decomposition.
* `ContinuousAlternatingMap.isOfType_one_zero_iff`,
  `ContinuousAlternatingMap.isOfType_zero_one_iff`, `ContinuousLinearMap.typeProjection_one_zero`
  and `ContinuousLinearMap.typeProjection_zero_one`: one-forms.
* `ContinuousAlternatingMap.IsOfType.map_smul_complex` and
  `ContinuousAlternatingMap.IsOfType.map_smul_conj`: on a complex vector space, one-forms of type
  `(1,0)` are complex-linear and one-forms of type `(0,1)` are conjugate-linear.
* `ContinuousAlternatingMap.eq_zero_of_alternatingDerivation_eq_smul`: for `J² = -1`, the
  derivation has no eigenvalues other than the type eigenvalues.
* `ContinuousAlternatingMap.IsOfType.curryLeftTopological_sub_I_smul` and
  `ContinuousAlternatingMap.IsOfType.curryLeftTopological_add_I_smul`: inserting `2 v^(1,0)`,
  respectively `2 v^(0,1)`, in the complex-multilinear extension to the complexification of `V`
  lowers the holomorphic, respectively antiholomorphic, degree by one.
* `ContinuousAlternatingMap.IsOfType.apply_update_eq_neg_I_smul` and
  `ContinuousAlternatingMap.IsOfType.map_update_smul_conj`: forms of type `(0,k)` are
  conjugate-linear in each argument.
* `ContinuousAlternatingMap.IsOfType.apply_update_eq_I_smul`,
  `ContinuousAlternatingMap.isOfType_of_apply_update_eq_I_smul` and
  `ContinuousAlternatingMap.IsOfType.map_update_smul`: the forms of type `(k,0)` are those that are
  complex-linear in each argument.
* `ContinuousAlternatingMap.IsOfType.apply_eq_sum_prod_conj_smul` and
  `ContinuousAlternatingMap.IsOfType.eq_zero_of_forall_apply_orderEmbOfFin`: forms of type `(0,k)`
  on `ι → ℂ` are determined by their values on increasing families of coordinate vectors.
* `ContinuousAlternatingMap.conjCoordForm`: the form `d(conj z_(e 0)) ∧ ⋯ ∧ d(conj z_(e (k - 1)))`
  on `ι → ℂ`, of type `(0,k)`.
* `ContinuousLinearMap.typeProjection_two_zero_apply`,
  `ContinuousLinearMap.typeProjection_one_one_apply` and
  `ContinuousLinearMap.typeProjection_zero_two_apply`: the type components of two-forms, in terms
  of the values of the form with `J` applied to its arguments.

## Implementation notes

The polynomial identity is proved by induction on the degree. Inserting a vector `v` as the first
argument, the combinations `ι_v ∓ I • ι_{J v}` of interior products
(`ContinuousAlternatingMap.curryLeftTopologicalLinear`) intertwine the derivation on `(k+1)`-forms
with the derivation on `k`-forms shifted by `±I`. For a form of type `(0,k+1)`, the combination
`ι_v - I • ι_{J v}` is thus an eigenvector with eigenvalue `-(k + 2) * I`, which is not a type
eigenvalue on `k`-forms, so it vanishes: this is the conjugate-linearity in the first argument.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 1.2.
-/

public section

noncomputable section

open Complex Polynomial Function
open ContinuousAlternatingMap (curryLeftTopologicalLinear curryLeftTopologicalLinear_apply
  curryLeftTopologicalLinear_neg curryLeftTopological_apply_apply)
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  {F G : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]
  [AddCommGroup G] [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G]
  [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousConstSMul ℂ G]

namespace ContinuousLinearMap

section Derivation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The form obtained by applying `J` to the `i`-th argument. -/
private def compSlot (J : V →L[ℝ] V) (ω : V [⋀^ι]→L[ℝ] F) (i : ι) :
    ContinuousMultilinearMap ℝ (fun _ : ι ↦ V) F :=
  ω.toContinuousMultilinearMap.compContinuousLinearMap (update (fun _ ↦ .id ℝ V) i J)

omit [Module ℂ F] [IsScalarTower ℝ ℂ F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]
  [Fintype ι] in
private lemma compSlot_apply (J : V →L[ℝ] V) (ω : V [⋀^ι]→L[ℝ] F) (i : ι) (v : ι → V) :
    compSlot J ω i v = ω (update v i (J (v i))) := by
  simp only [compSlot, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  refine congrArg ω (funext fun j ↦ ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [update_of_ne hj]

/-- An endomorphism `J` of `V` acts on alternating maps on `V` as a derivation: the result is the
sum, over all arguments, of the alternating map with `J` applied to that argument. -/
def alternatingDerivation (J : V →L[ℝ] V) :
    (V [⋀^ι]→L[ℝ] F) →ₗ[ℂ] V [⋀^ι]→L[ℝ] F where
  toFun ω := ⟨∑ i, compSlot J ω i, fun v _ _ hv hab ↦ by
    simpa [sum_apply, compSlot_apply] using
      ((J : V →ₗ[ℝ] V).alternatingDerivation ω.toAlternatingMap).map_eq_zero_of_eq v hv hab⟩
  map_add' ω ω' := by
    ext v
    simp [sum_apply, compSlot_apply, Finset.sum_add_distrib]
  map_smul' c ω := by
    ext v
    simp [sum_apply, compSlot_apply, Finset.smul_sum]

theorem alternatingDerivation_apply (J : V →L[ℝ] V) (ω : V [⋀^ι]→L[ℝ] F) (v : ι → V) :
    J.alternatingDerivation ω v = ∑ i, ω (update v i (J (v i))) := by
  simp [alternatingDerivation, sum_apply, compSlot_apply]

/-- On a one-form, the derivation is precomposition with `J`. -/
theorem alternatingDerivation_apply_vecCons_fin_one (J : V →L[ℝ] V) (α : V [⋀^Fin 1]→L[ℝ] F)
    (v : V) : J.alternatingDerivation α ![v] = α ![J v] := by
  rw [alternatingDerivation_apply, Fin.sum_univ_one]
  exact congrArg α (by ext i; fin_cases i; rfl)

/-- The derivation is natural for pullback along a map intertwining the endomorphisms. -/
theorem alternatingDerivation_compContinuousLinearMap {J : V →L[ℝ] V} {K : W →L[ℝ] W}
    {f : W →L[ℝ] V} (hf : ∀ w, J (f w) = f (K w)) (ω : V [⋀^ι]→L[ℝ] F) :
    K.alternatingDerivation (ω.compContinuousLinearMap f) =
      (J.alternatingDerivation ω).compContinuousLinearMap f := by
  ext v
  simp only [alternatingDerivation_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ω ?_
  rw [comp_update]
  simp [hf]

/-- The derivation commutes with real-linear coefficient maps. -/
theorem alternatingDerivation_compContinuousAlternatingMap (J : V →L[ℝ] V) (L : F →L[ℝ] G)
    (ω : V [⋀^ι]→L[ℝ] F) :
    J.alternatingDerivation (L.compContinuousAlternatingMap ω) =
      L.compContinuousAlternatingMap (J.alternatingDerivation ω) := by
  ext v
  simp [alternatingDerivation_apply]

end Derivation

end ContinuousLinearMap

namespace ContinuousAlternatingMap

section IsOfType

variable {k : ℕ} {J : V →L[ℝ] V} {ω ω' : V [⋀^Fin k]→L[ℝ] F} {p q : ℕ}

/-- A complex-valued `k`-form `ω` has type `(p,q)` for `J` when `p + q = k` and the derivation
induced by `J` acts on `ω` as multiplication by `(p - q) * I`. For an almost complex structure
`J`, these are the forms whose complex-multilinear extension to the complexification vanishes
unless exactly `p` of its arguments are of type `(1,0)` and the other `q` of type `(0,1)`. -/
def IsOfType (ω : V [⋀^Fin k]→L[ℝ] F) (J : V →L[ℝ] V) (p q : ℕ) : Prop :=
  p + q = k ∧ J.alternatingDerivation ω = (((p : ℂ) - q) * I) • ω

theorem isOfType_iff : ω.IsOfType J p q ↔
    p + q = k ∧ J.alternatingDerivation ω = (((p : ℂ) - q) * I) • ω :=
  Iff.rfl

/-- Every complex-valued function, as a `0`-form, has type `(0,0)`. -/
theorem isOfType_zero_zero (ω : V [⋀^Fin 0]→L[ℝ] F) (J : V →L[ℝ] V) : ω.IsOfType J 0 0 :=
  ⟨rfl, by ext v; simp [ContinuousLinearMap.alternatingDerivation_apply]⟩

end IsOfType

end ContinuousAlternatingMap

namespace ContinuousLinearMap

section Polynomial

/-- The eigenvalue of the derivation on forms of type `(p,q)`. -/
private def typeEigenvalue (pq : ℕ × ℕ) : ℂ :=
  ((pq.1 : ℂ) - pq.2) * I

private lemma typeEigenvalue_injOn (k : ℕ) :
    Set.InjOn typeEigenvalue (Finset.antidiagonal k : Set (ℕ × ℕ)) := by
  rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' h
  simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hpq hpq'
  have h' : (p : ℤ) - q = p' - q' := by
    exact_mod_cast mul_right_cancel₀ I_ne_zero (h : ((p : ℂ) - q) * I = ((p' : ℂ) - q') * I)
  ext <;> simp only <;> omega

end Polynomial

variable {J : V →L[ℝ] V} {k : ℕ}

section TypeProjection

variable (J) in
/-- The Lagrange basis polynomial at `(p - q) * I` of the nodes `(p' - q') * I`, `p' + q' = k`,
evaluated at the derivation induced by `J` on complex-valued `k`-forms. For `J² = -1` this is the
projection onto the forms of type `(p,q)` for `J`, and it vanishes unless `p + q = k`. -/
def typeProjection (p q : ℕ) : Module.End ℂ (V [⋀^Fin k]→L[ℝ] F) :=
  aeval J.alternatingDerivation (Lagrange.basis (Finset.antidiagonal k) typeEigenvalue (p, q))

variable (k) in
/-- The polynomial defining the type projections: the Lagrange basis polynomial at `(p - q) * I`
of the nodes `(p' - q') * I`, `p' + q' = k`. It does not depend on `J`, so the type projections
of any endomorphism are this polynomial evaluated at its derivation. -/
def typePolynomial (p q : ℕ) : ℂ[X] :=
  Lagrange.basis (Finset.antidiagonal k) typeEigenvalue (p, q)

variable (J) in
/-- The type projection is the type polynomial evaluated at the derivation. -/
theorem typeProjection_eq_aeval (p q : ℕ) :
    (J.typeProjection p q : Module.End ℂ (V [⋀^Fin k]→L[ℝ] F)) =
      aeval J.alternatingDerivation (typePolynomial k p q) :=
  (rfl)

variable {ω : V [⋀^Fin k]→L[ℝ] F} {p q p' q' : ℕ}

private lemma aeval_apply_of_isOfType (h : ω.IsOfType J p q) (g : ℂ[X]) :
    aeval (J.alternatingDerivation : Module.End ℂ (V [⋀^Fin k]→L[ℝ] F)) g ω =
      g.eval (typeEigenvalue (p, q)) • ω :=
  Module.End.aeval_apply_of_mem_apply_eq_smul h.2

/-- The projection onto type `(p,q)` fixes the forms of type `(p,q)`. -/
@[simp]
theorem _root_.ContinuousAlternatingMap.IsOfType.typeProjection_self (h : ω.IsOfType J p q) :
    J.typeProjection p q ω = ω := by
  rw [typeProjection, aeval_apply_of_isOfType h,
    Lagrange.eval_basis_self (typeEigenvalue_injOn k) (by simpa using h.1), one_smul]

/-- The projection onto any other type annihilates the forms of type `(p,q)`. -/
theorem _root_.ContinuousAlternatingMap.IsOfType.typeProjection_of_ne (h : ω.IsOfType J p q)
    (hne : (p', q') ≠ (p, q)) : J.typeProjection p' q' ω = 0 := by
  rw [typeProjection, aeval_apply_of_isOfType h,
    Lagrange.eval_basis_of_ne hne (by simpa using h.1), zero_smul]

/-- On one-forms, `J.typeProjection 1 0` sends `α` to `(α - I • α ∘ J) / 2`. For `J² = -1`, this is
the type-`(1,0)` component of `α`. -/
theorem typeProjection_one_zero (J : V →L[ℝ] V) :
    (J.typeProjection 1 0 : Module.End ℂ (V [⋀^Fin 1]→L[ℝ] F)) =
      (2 : ℂ)⁻¹ • (1 - I • J.alternatingDerivation) := by
  have h : Finset.antidiagonal 1 = {(1, 0), (0, 1)} := by decide
  rw [typeProjection, h, Lagrange.basis_pair_left (by decide)]
  ext ω v
  simp only [Lagrange.basisDivisor, typeEigenvalue, Nat.cast_one, CharP.cast_eq_zero, sub_zero,
    one_mul, zero_sub, neg_mul, sub_neg_eq_add, map_neg, map_mul, aeval_C, map_add, aeval_X,
    mul_apply_eq_comp, LinearMap.add_apply, Module.algebraMap_end_apply,
    add_apply, FunLike.coe_smul, Pi.smul_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    FunLike.coe_sub, Pi.sub_apply]
  rw [← two_mul, mul_inv, inv_I]
  match_scalars <;> ring_nf
  norm_num

/-- On one-forms, `J.typeProjection 0 1` sends `α` to `(α + I • α ∘ J) / 2`. For `J² = -1`, this is
the type-`(0,1)` component of `α`. -/
theorem typeProjection_zero_one (J : V →L[ℝ] V) :
    (J.typeProjection 0 1 : Module.End ℂ (V [⋀^Fin 1]→L[ℝ] F)) =
      (2 : ℂ)⁻¹ • (1 + I • J.alternatingDerivation) := by
  have h : Finset.antidiagonal 1 = {(1, 0), (0, 1)} := by decide
  rw [typeProjection, h, Lagrange.basis_pair_right (by decide)]
  ext ω v
  simp only [Lagrange.basisDivisor, typeEigenvalue, CharP.cast_eq_zero, Nat.cast_one, zero_sub,
    neg_mul, one_mul, sub_zero, map_mul, aeval_C, aeval_sub, aeval_X, mul_apply_eq_comp,
    LinearMap.sub_apply, Module.algebraMap_end_apply, FunLike.coe_smul,
    FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_add, LinearMap.add_apply,
    LinearMap.smul_apply, one_apply_eq_self, add_apply]
  rw [← neg_add', ← two_mul, inv_neg, mul_inv, inv_I]
  match_scalars <;> ring_nf
  norm_num

end TypeProjection

section Decomposition

section Interior

variable [ContinuousConstSMul ℝ F] {n : ℕ}

end Interior

section Nodal

variable [ContinuousConstSMul ℝ F]

end Nodal

variable {ω : V [⋀^Fin k]→L[ℝ] F} {p q p' q' : ℕ}

end Decomposition

end ContinuousLinearMap

namespace ContinuousAlternatingMap

section TypeZero

variable {J : V →L[ℝ] V} {k : ℕ}

section ComplexSpace

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
  [TopologicalSpace U] [ContinuousConstSMul ℂ U] {ω : U [⋀^Fin k]→L[ℝ] F}

end ComplexSpace

section Coordinates

variable {ι : Type*}

end Coordinates

end TypeZero

section Contraction

variable [ContinuousConstSMul ℝ F] {J : V →L[ℝ] V} {n p q : ℕ} {ω : V [⋀^Fin (n + 1)]→L[ℝ] F}

end Contraction

end ContinuousAlternatingMap
