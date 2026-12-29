/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/RingTheory/Derivation/DifferentialOperator.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.FilteredAlgebra.Basic
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.RingTheory.Ideal.IsAugmentation

/-!
# Differential operators of finite order

Let `A` be a commutative `R`-algebra and `M`, `N` modules over `A`. Grothendieck's algebraic
definition of differential operators uses only commutators with multiplication by elements of
`A`. For an `R`-linear map `D : M →ₗ[R] N` and `a : A`, the commutator
`smulCommutator R a D` is `x ↦ D (a • x) - a • D x`. The `R`-submodule
`differentialOperators R A M N m` of operators of order at most `m` is defined recursively:
order at most `0` means `A`-linear, and `D` has order at most `m + 1` when every commutator
`smulCommutator R a D` has order at most `m`.

For the algebra of smooth functions on a manifold acting on spaces of smooth sections of vector
bundles, this is the classical characterisation of linear differential operators of order at
most `m` by the vanishing of `(m + 1)`-fold commutators with multiplication by functions, and
the iterated commutator `[⋯[P, f], …, f]` with `m` copies of `f` is `m!` times the principal
symbol of `P` evaluated at `df`. This file develops the algebraic theory:

* `mem_differentialOperators_iff_forall_list_prod`: order at most `m` means that every
  `(m + 1)`-fold iterated commutator vanishes; the commutators with different elements commute
  (`smulCommutator_comm`).
* `sum_smulCommutator_smulCommutator_eq_add_sub`: for every finite family `aᵢ`, with
  `h = ∑ᵢ aᵢ ^ 2`, `∑ᵢ [[D, aᵢ], aᵢ] = D (h • ·) + h • D - 2 • ∑ᵢ aᵢ • D (aᵢ • ·)`.
* `sum_smulCommutator_smulCommutator_eq`: for `∑ᵢ aᵢ ^ 2 = 1`,
  `∑ᵢ [[D, aᵢ], aᵢ] = 2 • (D - ∑ᵢ aᵢ • D (aᵢ • ·))`, so localizing over a square partition of
  unity changes an operator only by double commutators. When `2` is invertible in `R`, `D` minus
  the operator `x ↦ ∑ᵢ aᵢ • D (aᵢ • x)` is `⅟2 • ∑ᵢ [[D, aᵢ], aᵢ]`
  (`sub_sum_smul_comp_lsmul_eq`).
* `differentialOperators_mono` and `comp_mem_differentialOperators`: the orders are increasing
  and add under composition, so the operators on `M` form a filtered ring
  (`SetLike.GradedMonoid`).
* `lie_mem_differentialOperators_add`: the commutator `⁅P, Q⁆` of operators on `N` of orders at
  most `m` and `k` has order at most `m + k`, since commutators with multiplication act on it as
  derivations (`smulCommutator_lie`). For operators on `A` itself it has order at most
  `m + k - 1` (`lie_mem_differentialOperators`): operators of order zero on `A` are
  multiplications and commute (`lie_eq_zero_of_mem_differentialOperators_zero`), so the graded
  ring of the order filtration is commutative.
* `Derivation.mem_differentialOperators_one` and `differentialOperatorsOneEquiv`: an operator
  `D : A →ₗ[R] M` has order at most one exactly when `D = δ + (· • m)` for a derivation `δ` and
  `m : M`, and this splitting is unique, with `m = D 1`.
* `AlgEquiv.conjDifferentialOperators`: conjugation `D ↦ e ∘ D ∘ e⁻¹` by an algebra isomorphism
  `e : A ≃ B` preserves the order of operators on the algebra itself. More generally, an operator
  intertwined with one of order at most `m` by a surjective algebra homomorphism has order at most
  `m` (`mem_differentialOperators_of_comp_eq_comp`), since the homomorphism also intertwines
  their commutators (`smulCommutator_comp_eq_comp`).
* `apply_mem_smul_top_of_mem_pow_smul_top`: an operator of order at most `m` sends
  `I ^ (m + 1) • M` into `I • N` for every ideal `I`, so the value of `D x` modulo `I` depends
  only on `x` modulo `I ^ (m + 1)`. For the vanishing ideal of a point this is the statement
  that a differential operator of order `m` factors through `m`-jets.
  `mem_differentialOperators_iff_forall_apply_mem_smul_top` is the converse: when the points of
  `A` separate `N`, an operator that factors through `m`-jets at every point has order at most
  `m`.
* `mem_differentialOperators_of_intertwining`: the order of an operator can be checked after
  mapping to a jointly injective family of targets, for instance on the members of an open
  cover.
* `comp_comp_mem_differentialOperators`: sandwiching `D` between maps `ρ` and `σ` that intertwine
  multiplication by each `b` with multiplication by some `a` preserves the order, since the
  commutator of `σ ∘ D ∘ ρ` with `b` is `σ ∘ [D, a] ∘ ρ` (`smulCommutator_comp_comp`). This reads
  operators on a manifold in a chart through cutoffs.
* `restrictScalars_mem_differentialOperators`: for a tower `R → S → A`, restricting the scalars
  of an `S`-linear operator to `R` preserves its order over `A`.
* `smulCommutator_pow_comp_of_mem`: the top iterated commutators of a composition multiply,
  `ad_a ^ (m + k) (P ∘ Q) = (m + k).choose m • (ad_a ^ m P ∘ ad_a ^ k Q)`. Dividing by
  factorials over a `ℚ`-algebra, this is multiplicativity of principal symbols.
* `Derivation.smulCommutator_pow_pow_apply`: the `n`-fold commutator of the `n`-th power of a
  derivation `δ` with multiplication by `a` is multiplication by `n! (δ a) ^ n`, so `δ ^ (n + 1)`
  does not have order at most `n` unless `(n + 1)! (δ a) ^ (n + 1) = 0` for all `a`
  (`Derivation.pow_succ_notMem_differentialOperators`). In a reduced algebra without additive
  torsion, `δ ^ (n + 1)` therefore has order at most `n` only when `δ = 0`
  (`Derivation.pow_succ_mem_differentialOperators_iff`).
* `derivative_comp_derivative_notMem_differentialOperators_one`: the second derivative on
  `R[X]` does not have order one when `2 ≠ 0` in `R`, since `[[∂², X], X] = 2`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, §§12, 19.
-/

public section

open Finset

namespace TauCeti

section

variable (R : Type*) {A M N O : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [AddCommGroup O] [Module A O] [Module R O] [IsScalarTower R A O]

/-! ### Commutators with scalar multiplication -/

/-- The commutator `x ↦ D (a • x) - a • D x` of an `R`-linear map `D : M →ₗ[R] N` with
multiplication by `a : A`, as an `R`-linear operator on `M →ₗ[R] N`. -/
def smulCommutator (a : A) : Module.End R (M →ₗ[R] N) where
  toFun D :=
    D ∘ₗ Algebra.lsmul R R M a - Algebra.lsmul R R N a ∘ₗ D
  map_add' D E := by ext; simp only [LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, Algebra.lsmul_coe, smul_add]; abel
  map_smul' r D := by ext; simp [smul_sub, smul_comm a r]

variable {R}

@[simp]
theorem smulCommutator_apply_apply (a : A) (D : M →ₗ[R] N) (x : M) :
    smulCommutator R a D x = D (a • x) - a • D x := by
  simp [smulCommutator]

theorem apply_smul_eq_smulCommutator_add (a : A) (D : M →ₗ[R] N) (x : M) :
    D (a • x) = smulCommutator R a D x + a • D x := by
  simp

@[simp]
theorem smulCommutator_eq_zero_iff {a : A} {D : M →ₗ[R] N} :
    smulCommutator R a D = 0 ↔ ∀ x, D (a • x) = a • D x := by
  simp [LinearMap.ext_iff, sub_eq_zero]

theorem smulCommutator_add (a b : A) :
    smulCommutator R (a + b) = (smulCommutator R a + smulCommutator R b :
      Module.End R (M →ₗ[R] N)) := by
  ext D x; simp only [smulCommutator_apply_apply, add_smul, map_add, LinearMap.add_apply]; abel

@[simp]
theorem smulCommutator_algebraMap (r : R) :
    smulCommutator R (algebraMap R A r) = (0 : Module.End R (M →ₗ[R] N)) := by
  ext; simp

/-- Commutators with multiplication by two elements commute: both iterated commutators equal
`x ↦ D ((a * b) • x) - a • D (b • x) - b • D (a • x) + (a * b) • D x`. -/
theorem smulCommutator_comm (a b : A) (D : M →ₗ[R] N) :
    smulCommutator R a (smulCommutator R b D) = smulCommutator R b (smulCommutator R a D) := by
  ext x
  simp only [smulCommutator_apply_apply, smul_sub, smul_smul, mul_comm a b]
  abel

theorem commute_smulCommutator (a b : A) :
    Commute (smulCommutator R a : Module.End R (M →ₗ[R] N)) (smulCommutator R b) :=
  LinearMap.ext fun D ↦ smulCommutator_comm a b D

/-- The commutator with a product: `[D, a * b] = a • [D, b] + b • [D, a] + [[D, a], b]`. -/
theorem smulCommutator_mul (a b : A) (D : M →ₗ[R] N) :
    smulCommutator R (a * b) D =
      a • smulCommutator R b D + b • smulCommutator R a D +
        smulCommutator R b (smulCommutator R a D) := by
  ext x
  simp only [smulCommutator_apply_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_sub,
    smul_smul, mul_comm b a]
  abel

theorem smulCommutator_smul (r : R) (a : A) :
    smulCommutator R (r • a) = (r • smulCommutator R a : Module.End R (M →ₗ[R] N)) := by
  ext D x
  simp [smul_assoc, smul_sub]

/-- The commutator with `a` commutes with multiplying the values of an operator by `g : A`. -/
theorem smulCommutator_apply_smul (a g : A) (D : M →ₗ[R] N) :
    smulCommutator R a (g • D) = g • smulCommutator R a D := by
  ext x
  simp [smul_sub, smul_comm g a]

/-- An iterated commutator commutes with each further commutator. -/
theorem commute_smulCommutator_list_prod {m : ℕ} (b : A) (a : Fin m → A) :
    Commute (smulCommutator R b : Module.End R (M →ₗ[R] N))
      (List.ofFn fun i ↦ smulCommutator R (a i)).prod :=
  Commute.list_prod_right _ _ fun _ hc ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact commute_smulCommutator _ _

/-- Iterated commutators commute with multiplying the values of an operator by `g : A`. -/
theorem list_prod_smulCommutator_apply_smul {m : ℕ} (a : Fin m → A) (g : A) (D : M →ₗ[R] N) :
    (List.ofFn fun i ↦ smulCommutator R (a i)).prod (g • D) =
      g • (List.ofFn fun i ↦ smulCommutator R (a i)).prod D := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, ih, smulCommutator_apply_smul]

/-- The Leibniz rule for commutators of a composition:
`[P ∘ Q, a] = P ∘ [Q, a] + [P, a] ∘ Q`. -/
theorem smulCommutator_comp (a : A) (P : N →ₗ[R] O) (Q : M →ₗ[R] N) :
    smulCommutator R a (P ∘ₗ Q) = P ∘ₗ smulCommutator R a Q + smulCommutator R a P ∘ₗ Q := by
  ext x
  simp only [smulCommutator_apply_apply, LinearMap.comp_apply, LinearMap.add_apply, map_sub]
  abel

/-- The general Leibniz rule for iterated commutators of a composition.

Adapted from `LieModule.toEnd_pow_lie` and `LieAlgebra.ad_pow_lie` in Mathlib. -/
theorem smulCommutator_pow_comp (a : A) (P : N →ₗ[R] O) (Q : M →ₗ[R] N) (n : ℕ) :
    (smulCommutator R a ^ n) (P ∘ₗ Q) =
      ∑ ij ∈ antidiagonal n,
        n.choose ij.1 • ((smulCommutator R a ^ ij.1) P ∘ₗ (smulCommutator R a ^ ij.2) Q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j ↦ (smulCommutator R a ^ i) P ∘ₗ (smulCommutator R a ^ j) Q) n]
    simp only [pow_succ', mul_apply_eq_comp, ih, map_sum, map_nsmul, smulCommutator_comp,
      nsmul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ij hij ↦ ?_
    rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

/-! ### The order filtration -/

variable (R A M N) in
/-- The `R`-submodule of differential operators `M → N` of order at most `m`, in the sense of
Grothendieck: order at most `0` means commuting with multiplication by every `a : A`, and `D`
has order at most `m + 1` when every commutator `smulCommutator R a D` has order at most `m`. -/
def differentialOperators : ℕ → Submodule R (M →ₗ[R] N)
  | 0 => ⨅ a : A, LinearMap.ker (smulCommutator R a)
  | m + 1 => ⨅ a : A, (differentialOperators m).comap (smulCommutator R a)

theorem mem_differentialOperators_zero_iff_smulCommutator {D : M →ₗ[R] N} :
    D ∈ differentialOperators R A M N 0 ↔ ∀ a : A, smulCommutator R a D = 0 := by
  simp [differentialOperators, Submodule.mem_iInf]

/-- An operator has order at most `0` exactly when it is `A`-linear. -/
theorem mem_differentialOperators_zero_iff {D : M →ₗ[R] N} :
    D ∈ differentialOperators R A M N 0 ↔ ∀ (a : A) (x : M), D (a • x) = a • D x := by
  simp [mem_differentialOperators_zero_iff_smulCommutator]

theorem mem_differentialOperators_succ_iff {D : M →ₗ[R] N} {m : ℕ} :
    D ∈ differentialOperators R A M N (m + 1) ↔
      ∀ a : A, smulCommutator R a D ∈ differentialOperators R A M N m := by
  simp [differentialOperators, Submodule.mem_iInf]

theorem smulCommutator_mem_differentialOperators {D : M →ₗ[R] N} {m : ℕ}
    (hD : D ∈ differentialOperators R A M N (m + 1)) (a : A) :
    smulCommutator R a D ∈ differentialOperators R A M N m :=
  mem_differentialOperators_succ_iff.1 hD a

theorem smulCommutator_eq_zero_of_mem_differentialOperators_zero {D : M →ₗ[R] N}
    (hD : D ∈ differentialOperators R A M N 0) (a : A) : smulCommutator R a D = 0 :=
  mem_differentialOperators_zero_iff_smulCommutator.1 hD a

/-- An `A`-linear map is a differential operator of order `0`. -/
theorem _root_.LinearMap.restrictScalars_mem_differentialOperators_zero (f : M →ₗ[A] N) :
    f.restrictScalars R ∈ differentialOperators R A M N 0 :=
  mem_differentialOperators_zero_iff.2 fun a x ↦ by simp

theorem differentialOperators_le_succ (m : ℕ) :
    differentialOperators R A M N m ≤ differentialOperators R A M N (m + 1) := by
  induction m with
  | zero =>
    intro D hD
    rw [mem_differentialOperators_succ_iff]
    intro a
    rw [smulCommutator_eq_zero_of_mem_differentialOperators_zero hD a]
    exact zero_mem _
  | succ m ih =>
    intro D hD
    rw [mem_differentialOperators_succ_iff] at hD ⊢
    exact fun a ↦ ih (hD a)

theorem differentialOperators_mono : Monotone (differentialOperators R A M N) :=
  monotone_nat_of_le_succ differentialOperators_le_succ

theorem smulCommutator_pow_mem_differentialOperators {D : M →ₗ[R] N} {m j : ℕ}
    (hD : D ∈ differentialOperators R A M N (m + j)) (a : A) :
    (smulCommutator R a ^ j) D ∈ differentialOperators R A M N m := by
  induction j generalizing D with
  | zero => simpa using hD
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact ih (smulCommutator_mem_differentialOperators hD a)

/-- An `m`-fold iterated commutator lowers the order by `m`. -/
theorem list_prod_smulCommutator_mem_differentialOperators {D : M →ₗ[R] N} {m k : ℕ}
    (hD : D ∈ differentialOperators R A M N (k + m)) (a : Fin m → A) :
    (List.ofFn fun i ↦ smulCommutator R (a i)).prod D ∈ differentialOperators R A M N k := by
  induction m generalizing k D with
  | zero => simpa using hD
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, (commute_smulCommutator_list_prod _ _).eq,
      mul_apply_eq_comp]
    exact ih (smulCommutator_mem_differentialOperators (by rwa [← add_assoc] at hD) _) _

/-- The `j`-fold commutator of an operator of order at most `m` vanishes when `m < j`. -/
theorem smulCommutator_pow_eq_zero {D : M →ₗ[R] N} {m j : ℕ}
    (hD : D ∈ differentialOperators R A M N m) (hj : m < j) (a : A) :
    (smulCommutator R a ^ j) D = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hj
  -- The `m`-fold commutator has order zero, so the `(m + 1)`-fold commutator vanishes.
  have hm : (smulCommutator R a ^ m) D ∈ differentialOperators R A M N 0 :=
    smulCommutator_pow_mem_differentialOperators (by simpa using hD) a
  have hzero : (smulCommutator R a ^ (m + 1)) D = 0 := by
    rw [pow_succ', mul_apply_eq_comp, smulCommutator_eq_zero_of_mem_differentialOperators_zero hm]
  have ht : m + t + 1 = t + (m + 1) := by omega
  rw [ht, pow_add, mul_apply_eq_comp, hzero, map_zero]

/-- Orders add under composition. -/
theorem comp_mem_differentialOperators {P : N →ₗ[R] O} {Q : M →ₗ[R] N} {m k : ℕ}
    (hP : P ∈ differentialOperators R A N O m) (hQ : Q ∈ differentialOperators R A M N k) :
    P ∘ₗ Q ∈ differentialOperators R A M O (m + k) := by
  induction h : m + k generalizing m k P Q with
  | zero =>
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ k = 0 := by omega
    rw [mem_differentialOperators_zero_iff] at hP hQ ⊢
    intro a x
    simp [hP, hQ]
  | succ n ih =>
    rw [mem_differentialOperators_succ_iff]
    intro a
    rw [smulCommutator_comp]
    refine add_mem ?_ ?_
    · rcases k with _ | k
      · simp [smulCommutator_eq_zero_of_mem_differentialOperators_zero hQ a]
      · exact ih hP (smulCommutator_mem_differentialOperators hQ a) (by omega)
    · rcases m with _ | m
      · simp [smulCommutator_eq_zero_of_mem_differentialOperators_zero hP a]
      · exact ih (smulCommutator_mem_differentialOperators hP a) hQ (by omega)

variable (R A N) in
/-- The differential operators on `N` form a filtered ring under composition. -/
instance : SetLike.GradedMonoid (differentialOperators R A N N) where
  one_mem := LinearMap.restrictScalars_mem_differentialOperators_zero (LinearMap.id : N →ₗ[A] N)
  mul_mem _ _ _ _ hP hQ := comp_mem_differentialOperators hP hQ

/-- The top iterated commutators of a composition multiply: for `P` of order at most `m` and
`Q` of order at most `k`, the `(m + k)`-fold commutator of `P ∘ Q` with `a` is
`(m + k).choose m` times the composition of the `m`-fold commutator of `P` with the `k`-fold
commutator of `Q`. -/
theorem smulCommutator_pow_comp_of_mem {P : N →ₗ[R] O} {Q : M →ₗ[R] N} {m k : ℕ}
    (hP : P ∈ differentialOperators R A N O m) (hQ : Q ∈ differentialOperators R A M N k)
    (a : A) :
    (smulCommutator R a ^ (m + k)) (P ∘ₗ Q) =
      (m + k).choose m • ((smulCommutator R a ^ m) P ∘ₗ (smulCommutator R a ^ k) Q) := by
  rw [smulCommutator_pow_comp, sum_eq_single (m, k)]
  · rintro ⟨i, j⟩ hij hne
    rw [mem_antidiagonal] at hij
    have him : i ≠ m := by rintro rfl; exact hne (by simp; omega)
    rcases lt_or_gt_of_ne him with h | h
    · have hkj : k < j := by omega
      simp [smulCommutator_pow_eq_zero hQ hkj a]
    · simp [smulCommutator_pow_eq_zero hP h a]
  · simp

/-! ### Locality: differential operators factor through jets -/

/-- A differential operator of order at most `m` sends `I ^ (m + 1) • M` into `I • N`. Thus the
class of `D x` modulo `I • N` depends only on the class of `x` modulo `I ^ (m + 1) • M`. -/
theorem apply_mem_smul_top_of_mem_pow_smul_top {D : M →ₗ[R] N} {m : ℕ}
    (hD : D ∈ differentialOperators R A M N m) (I : Ideal A) {x : M}
    (hx : x ∈ I ^ (m + 1) • (⊤ : Submodule A M)) : D x ∈ I • (⊤ : Submodule A N) := by
  induction m generalizing D x with
  | zero =>
    rw [zero_add, pow_one] at hx
    refine Submodule.smul_induction_on hx (fun a ha y _ ↦ ?_)
      fun y z hy hz ↦ by rw [map_add]; exact add_mem hy hz
    rw [mem_differentialOperators_zero_iff.1 hD]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  | succ m ih =>
    rw [pow_succ', Submodule.mul_smul] at hx
    refine Submodule.smul_induction_on hx (fun a ha y hy ↦ ?_)
      fun y z hy hz ↦ by rw [map_add]; exact add_mem hy hz
    rw [apply_smul_eq_smulCommutator_add]
    exact add_mem (ih (smulCommutator_mem_differentialOperators hD a) hy)
      (Submodule.smul_mem_smul ha Submodule.mem_top)

/-! ### Checking the order on a jointly injective family -/

end

section Neg

variable {R A M N : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

end Neg

/-! ### Sandwiching between intertwining maps -/

section Sandwich

variable {R A B M N M' N' : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [AddCommMonoid M'] [Module B M'] [Module R M'] [IsScalarTower R B M']
  [AddCommGroup N'] [Module B N'] [Module R N'] [IsScalarTower R B N']
  {ρ : M' →ₗ[R] M} {σ : N →ₗ[R] N'} {a : A} {b : B}

/-- Let `ρ : M' → M` and `σ : N → N'` intertwine multiplication by `b : B` with multiplication by
`a : A`, in the sense that `ρ (b • x) = a • ρ x` and `σ (a • y) = b • σ y`. Then the commutator
with `b` of the sandwiched operator `σ ∘ D ∘ ρ` is the sandwiched commutator of `D` with `a`. -/
theorem smulCommutator_comp_comp (hρ : ∀ x, ρ (b • x) = a • ρ x)
    (hσ : ∀ y, σ (a • y) = b • σ y) (D : M →ₗ[R] N) :
    smulCommutator R b (σ ∘ₗ D ∘ₗ ρ) = σ ∘ₗ smulCommutator R a D ∘ₗ ρ := by
  ext x
  simp [hρ, hσ]

/-- The iterated form of `TauCeti.smulCommutator_comp_comp`. -/
theorem smulCommutator_pow_comp_comp (hρ : ∀ x, ρ (b • x) = a • ρ x)
    (hσ : ∀ y, σ (a • y) = b • σ y) (D : M →ₗ[R] N) (k : ℕ) :
    (smulCommutator R b ^ k) (σ ∘ₗ D ∘ₗ ρ) = σ ∘ₗ (smulCommutator R a ^ k) D ∘ₗ ρ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, smulCommutator_comp_comp hρ hσ,
      pow_succ', mul_apply_eq_comp]

/-- **Sandwiching preserves the order.** Let `D : M → N` be a differential operator of order at
most `m` over `A`, and let `ρ : M' → M` and `σ : N → N'` be `R`-linear maps from and to modules
over a second algebra `B`, such that each `b : B` is intertwined by `ρ` and `σ` with some `a : A`:
`ρ (b • x) = a • ρ x` and `σ (a • y) = b • σ y`. Then `σ ∘ D ∘ ρ` is a differential operator of
order at most `m` over `B`. For instance, `ρ` may cut functions on a chart off and pull them back
to a manifold, and `σ` may push functions on the manifold forward to the chart and cut them off. -/
theorem comp_comp_mem_differentialOperators
    (h : ∀ b : B, ∃ a : A, (∀ x, ρ (b • x) = a • ρ x) ∧ ∀ y, σ (a • y) = b • σ y)
    {D : M →ₗ[R] N} {m : ℕ} (hD : D ∈ differentialOperators R A M N m) :
    σ ∘ₗ D ∘ₗ ρ ∈ differentialOperators R B M' N' m := by
  induction m generalizing D with
  | zero =>
    refine mem_differentialOperators_zero_iff_smulCommutator.2 fun b ↦ ?_
    obtain ⟨a, hρ, hσ⟩ := h b
    rw [smulCommutator_comp_comp hρ hσ,
      smulCommutator_eq_zero_of_mem_differentialOperators_zero hD, LinearMap.zero_comp,
      LinearMap.comp_zero]
  | succ m ih =>
    refine mem_differentialOperators_succ_iff.2 fun b ↦ ?_
    obtain ⟨a, hρ, hσ⟩ := h b
    rw [smulCommutator_comp_comp hρ hσ]
    exact ih (smulCommutator_mem_differentialOperators hD a)

end Sandwich

/-! ### Restriction of scalars -/

section RestrictScalars

variable {R S A M N : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring A] [Algebra R S]
  [Algebra R A] [Algebra S A]
  [AddCommMonoid M] [Module A M] [Module S M] [Module R M] [IsScalarTower S A M]
  [IsScalarTower R A M] [IsScalarTower R S M]
  [AddCommGroup N] [Module A N] [Module S N] [Module R N] [IsScalarTower S A N]
  [IsScalarTower R A N] [IsScalarTower R S N]

/-- The commutator with multiplication by `a` of an `S`-linear map, viewed as an `R`-linear map,
is its commutator as an `S`-linear map, viewed as an `R`-linear map. -/
@[simp]
theorem smulCommutator_restrictScalars (a : A) (D : M →ₗ[S] N) :
    smulCommutator R a (D.restrictScalars R) = (smulCommutator S a D).restrictScalars R := by
  ext x
  simp

/-- The iterated form of `TauCeti.smulCommutator_restrictScalars`: the `k`-fold commutator with
multiplication by `a` of an `S`-linear map, viewed as an `R`-linear map, is its `k`-fold commutator
as an `S`-linear map, viewed as an `R`-linear map. -/
@[simp]
theorem smulCommutator_pow_restrictScalars (a : A) (D : M →ₗ[S] N) (k : ℕ) :
    (smulCommutator R a ^ k) (D.restrictScalars R) =
      ((smulCommutator S a ^ k) D).restrictScalars R := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, smulCommutator_restrictScalars, pow_succ',
      mul_apply_eq_comp]

/-- **Restriction of scalars preserves the order.** For a tower `R → S → A`, an `S`-linear
differential operator of order at most `m` over `A` is also one when viewed as an `R`-linear map.
For instance a complex-linear differential operator between spaces of sections of complex vector
bundles, in the sense of commutators with complex-valued functions, is one as a real-linear map. -/
theorem restrictScalars_mem_differentialOperators {D : M →ₗ[S] N} {m : ℕ}
    (hD : D ∈ differentialOperators S A M N m) :
    D.restrictScalars R ∈ differentialOperators R A M N m := by
  induction m generalizing D with
  | zero =>
    exact mem_differentialOperators_zero_iff.2 fun a x ↦ mem_differentialOperators_zero_iff.1 hD a x
  | succ m ih =>
    refine mem_differentialOperators_succ_iff.2 fun a ↦ ?_
    rw [smulCommutator_restrictScalars]
    exact ih (smulCommutator_mem_differentialOperators hD a)

end RestrictScalars

/-! ### Detecting the order at points -/

section Points

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  {X : Type*} (ev : X → A →ₐ[R] R)

end Points

/-- Multiplication by an element of `A` is a differential operator of order `0`. -/
theorem _root_.LinearMap.mulLeft_mem_differentialOperators_zero {R A : Type*} [CommSemiring R]
    [CommRing A] [Algebra R A] (a : A) :
    LinearMap.mulLeft R a ∈ differentialOperators R A A A 0 :=
  mem_differentialOperators_zero_iff.2 fun b x ↦ by simp [mul_left_comm]

/-! ### First-order operators on the algebra -/

section FirstOrder

variable {R : Type*} {A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- A derivation is a differential operator of order at most one: its commutator with
multiplication by `a` is multiplication by `D a`. -/
theorem _root_.Derivation.mem_differentialOperators_one (D : Derivation R A M) :
    (D : A →ₗ[R] M) ∈ differentialOperators R A A M 1 := by
  rw [mem_differentialOperators_succ_iff]
  intro a
  rw [mem_differentialOperators_zero_iff]
  intro b x
  simp only [smulCommutator_apply_apply, Derivation.coeFn_coe, smul_eq_mul, Derivation.leibniz,
    add_sub_cancel_left, smul_smul]

end FirstOrder

/-! ### Commutators of operators on the algebra -/

section Commutator

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

end Commutator

/-! ### Powers of a derivation -/

section DerivationPow

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

end DerivationPow

/-! ### Transport along algebra isomorphisms -/

section Conj

variable {R A B : Type*} [CommSemiring R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (e : A ≃ₐ[R] B)

end Conj

/-! ### The second derivative on polynomials -/

end TauCeti
