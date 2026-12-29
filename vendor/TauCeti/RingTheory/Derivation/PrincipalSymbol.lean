/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/RingTheory/Derivation/PrincipalSymbol.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.RingTheory.Derivation.DifferentialOperator
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Ideal.Cotangent
import TauCeti.Algebra.Group.Semiconj

/-!
# The principal symbol of a differential operator by iterated commutators

Let `A` be a commutative `R`-algebra and `D : M →ₗ[R] N` a differential operator of order at
most `m` between `A`-modules, in Grothendieck's sense (`TauCeti.differentialOperators`). For
`a₁, …, aₘ : A` the iterated commutator `[⋯[D, a₁], …, aₘ]` is `A`-linear. As a function of the
`aᵢ` it is symmetric, additive, and a derivation in each slot, and for `m ≥ 1` it vanishes
identically exactly when `D` has order at most `m - 1`. Classically, for the smooth functions on
a manifold acting on smooth sections of vector bundles, its value at `a₁ = ⋯ = aₘ = f` is `m!`
times the principal symbol of `D` evaluated at the covector `df`, so the multilinear map is `m!`
times the polarization of the principal symbol.

The derivation property shows that the value modulo an ideal `I` depends only on the classes
of the `aᵢ ∈ I` in the algebraic cotangent module `I / I²`. For the vanishing ideal `I_x` of a
point `x` of a manifold, this module is the cotangent space `T_x*M`
(`TauCeti.smoothCotangentEquiv`), and `M / I_x M` is the fibre of a bundle at `x` when `M` is its
module of smooth sections. The descended map is then `m!` times the polarized principal symbol
at `x`, a symmetric multilinear map `T_x*M × ⋯ × T_x*M → Hom(E_x, F_x)`.

## Main definitions

* `TauCeti.commutatorSymbol`: the iterated commutator of an operator of order at most `m`, as an
  `R`-multilinear map `Aᵐ → (M →ₗ[A] N)`, `R`-linear in the operator.
* `TauCeti.commutatorSymbolDerivation`: the commutator symbol as a derivation in one slot.
* `TauCeti.cotangentSymbol`: its descent to an `A ⧸ I`-multilinear map
  `(I / I²)ᵐ → (M / I M →ₗ[A ⧸ I] N / I N)`.

## Main results

* `TauCeti.commutatorSymbol_apply_apply`: the commutator symbol is the iterated commutator.
* `TauCeti.commutatorSymbol_eq_zero_iff`: the commutator symbol of an operator of order at most
  `m + 1` vanishes if and only if the operator has order at most `m`.
* `TauCeti.commutatorSymbol_comp_perm`: the commutator symbol is symmetric.
* `TauCeti.commutatorSymbol_update_mul`: the Leibniz rule in each slot.
* `TauCeti.commutatorSymbol_add_algebraMap`: adding scalars to the entries does not change the
  commutator symbol.
* `TauCeti.commutatorSymbol_apply_sub_apply_prod_smul_mem_smul_top`: modulo an ideal `I`, the
  iterated commutator `[⋯[D, a₁], …, aₘ] x` with all `aᵢ ∈ I` is `D ((a₁ ⋯ aₘ) • x)`.
* `AlgEquiv.commutatorSymbol_conjDifferentialOperators`: the commutator symbol is natural under
  conjugation by algebra isomorphisms.
* `TauCeti.commutatorSymbol_apply_of_intertwining`: more generally, the commutator symbols of two
  operators intertwined by maps semilinear over a ring map are intertwined.
* `TauCeti.commutatorSymbol_apply_of_eq_comp_comp`: the commutator symbol of `σ ∘ D ∘ ρ`, for
  linear maps `ρ` and `σ`, is that of `D` sandwiched between `ρ` and `σ`.
* `TauCeti.commutatorSymbol_comp_const`: on the diagonal, commutator symbols multiply under
  composition, up to the binomial coefficient `(m + k).choose m`.
* `Derivation.commutatorSymbol_derivation`: the commutator symbol of a derivation `δ` at `f` is
  multiplication by `δ f`.
* `TauCeti.commutatorSymbol_apply_sub_apply_prod_smul_mem_smul_top`: for entries `a₁, …, aₘ` in
  an ideal `I`, the iterated commutator `[⋯[D, a₁], …, aₘ] x` is `D ((a₁ ⋯ aₘ) • x)` modulo `I`.
* `TauCeti.cotangentSymbol_toCotangent`: the cotangent symbol on classes of elements of `I`;
  `TauCeti.cotangentSymbol_comp_perm` and `TauCeti.cotangentSymbol_comp_const` give its symmetry
  and its composition law.
* `Polynomial.commutatorSymbol_derivative_comp_derivative`: for `∂²` on `R[X]` the commutator
  symbol at `(X, X)` is multiplication by `2`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, §12.
-/

public section

open Function

namespace TauCeti

section CommSemiring

variable (R : Type*) {A M N O : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [AddCommGroup O] [Module A O] [Module R O] [IsScalarTower R A O]

variable {R}

/-! ### The commutator symbol -/

/-- An operator of order at most `0`, as an `A`-linear map. -/
private def toLinearMapOfOrderZero : differentialOperators R A M N 0 →ₗ[R] M →ₗ[A] N where
  toFun D :=
    { toFun := D.val
      map_add' := map_add D.val
      map_smul' := mem_differentialOperators_zero_iff.1 D.property }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The commutator with `a`, from operators of order at most `m + 1` to order at most `m`, as a
bilinear map in the operator and `a`. -/
private def smulCommutatorOfOrderSucc {m : ℕ} :
    differentialOperators R A M N (m + 1) →ₗ[R] A →ₗ[R] differentialOperators R A M N m :=
  LinearMap.mk₂ R (fun D a ↦ ⟨smulCommutator R a D, smulCommutator_mem_differentialOperators
      D.property a⟩)
    (fun D E a ↦ by ext; simp) (fun r D a ↦ by ext; simp)
    (fun D a b ↦ by ext; simp [smulCommutator_add]) (fun r D a ↦ by ext; simp [smulCommutator_smul])

variable (R A M N) in
/-- The commutator symbol of a differential operator `D` of order at most `m`: the `R`-multilinear
map sending `(a₁, …, aₘ)` to the `A`-linear iterated commutator `[⋯[D, a₁], …, aₘ]`
(`commutatorSymbol_apply_apply`). It depends `R`-linearly on `D`. For the smooth functions on a
manifold acting on smooth sections of vector bundles, its value at `a₁ = ⋯ = aₘ = f` is `m!`
times the principal symbol of `D` at `df`. -/
def commutatorSymbol : (m : ℕ) →
    differentialOperators R A M N m →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ A) (M
        →ₗ[A] N)
  | 0 => (MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R) (fun _ : Fin 0 ↦ A)
      (M →ₗ[A] N)).toLinearMap ∘ₗ toLinearMapOfOrderZero
  | m + 1 => (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) (M →ₗ[A]
      N)).symm.toLinearMap ∘ₗ
      LinearMap.compRight R (commutatorSymbol m) ∘ₗ smulCommutatorOfOrderSucc

/-- The commutator symbol in `m + 1` slots: the commutator with the first entry, followed by the
commutator symbol of the result in the remaining slots. -/
theorem commutatorSymbol_succ_apply {m : ℕ} (D : differentialOperators R A M N (m + 1))
    (a : Fin (m + 1) → A) :
    commutatorSymbol R A M N (m + 1) D a =
      commutatorSymbol R A M N m
        ⟨smulCommutator R (a 0) D, smulCommutator_mem_differentialOperators D.property _⟩
        (Fin.tail a) :=
  (rfl)

/-- The commutator symbol is the iterated commutator. -/
@[simp]
theorem commutatorSymbol_apply_apply {m : ℕ} (D : differentialOperators R A M N m)
    (a : Fin m → A) (x : M) :
    commutatorSymbol R A M N m D a x =
      (List.ofFn fun i ↦ smulCommutator R (a i)).prod (D : M →ₗ[R] N) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [commutatorSymbol_succ_apply, ih, List.ofFn_succ, List.prod_cons,
      (commute_smulCommutator_list_prod _ _).eq, mul_apply_eq_comp]
    rfl

/-- The commutator symbol is symmetric. -/
theorem commutatorSymbol_comp_perm {m : ℕ} (D : differentialOperators R A M N m)
    (a : Fin m → A) (σ : Equiv.Perm (Fin m)) :
    commutatorSymbol R A M N m D (a ∘ σ) = commutatorSymbol R A M N m D a := by
  ext x
  simp only [commutatorSymbol_apply_apply]
  congr 2
  refine List.Perm.prod_eq' (σ.ofFn_comp_perm fun i ↦ smulCommutator R (a i)) ?_
  exact List.pairwise_ofFn.2 fun _ _ _ ↦ commute_smulCommutator _ _

/-- The Leibniz rule in the first slot. -/
theorem commutatorSymbol_cons_mul {m : ℕ} (D : differentialOperators R A M N (m + 1))
    (f g : A) (a : Fin m → A) :
    commutatorSymbol R A M N (m + 1) D (Fin.cons (f * g) a) =
      f • commutatorSymbol R A M N (m + 1) D (Fin.cons g a) +
        g • commutatorSymbol R A M N (m + 1) D (Fin.cons f a) := by
  set P := (List.ofFn fun i ↦ (smulCommutator R (a i) : Module.End R (M →ₗ[R] N))).prod
  have hcons (b : A) :
      (List.ofFn fun i ↦ smulCommutator R ((Fin.cons b a : Fin (m + 1) → A) i)).prod =
        P * smulCommutator R b := by
    rw [List.ofFn_succ, List.prod_cons, (commute_smulCommutator_list_prod _ _).eq]
    simp [P]
  -- The `(m + 2)`-fold commutator `P [[D, f], g]` of an operator of order `m + 1` vanishes.
  have hPD : P (D : M →ₗ[R] N) ∈ differentialOperators R A M N 1 :=
    list_prod_smulCommutator_mem_differentialOperators (by rw [add_comm]; exact D.property) a
  have h0 : P (smulCommutator R g (smulCommutator R f (D : M →ₗ[R] N))) = 0 := by
    rw [← (commute_smulCommutator_list_prod g a).apply_apply,
      ← (commute_smulCommutator_list_prod f a).apply_apply,
      smulCommutator_eq_zero_of_mem_differentialOperators_zero
        (smulCommutator_mem_differentialOperators hPD f) g]
  have hP (c : A) (E : M →ₗ[R] N) : P (c • E) = c • P E := list_prod_smulCommutator_apply_smul a c E
  ext x
  simp only [commutatorSymbol_apply_apply, hcons, mul_apply_eq_comp, smulCommutator_mul, map_add,
    hP, h0, add_zero, LinearMap.add_apply, LinearMap.smul_apply]

/-- The Leibniz rule in each slot: the commutator symbol is a derivation in each entry. -/
theorem commutatorSymbol_update_mul {m : ℕ} (D : differentialOperators R A M N m)
    (a : Fin m → A) (i : Fin m) (f g : A) :
    commutatorSymbol R A M N m D (update a i (f * g)) =
      f • commutatorSymbol R A M N m D (update a i g) +
        g • commutatorSymbol R A M N m D (update a i f) := by
  rcases m with _ | m
  · exact i.elim0
  -- Move the slot `i` to the front by the transposition of `0` and `i`.
  have key (h : A) : commutatorSymbol R A M N (m + 1) D (update a i h) =
      commutatorSymbol R A M N (m + 1) D (Fin.cons h (Fin.tail (a ∘ Equiv.swap 0 i))) := by
    rw [← commutatorSymbol_comp_perm D _ (Equiv.swap 0 i), update_comp_equiv,
      Equiv.symm_swap, Equiv.swap_apply_right, ← Fin.update_cons_zero ((a ∘ Equiv.swap 0 i) 0),
      Fin.cons_self_tail]
  rw [key, key, key, commutatorSymbol_cons_mul]

/-- Adding scalars to the entries does not change the commutator symbol: the commutator with
multiplication by a scalar vanishes. -/
@[simp]
theorem commutatorSymbol_add_algebraMap {m : ℕ} (D : differentialOperators R A M N m)
    (a : Fin m → A) (r : Fin m → R) :
    commutatorSymbol R A M N m D (fun i ↦ a i + algebraMap R A (r i)) =
      commutatorSymbol R A M N m D a := by
  ext x
  simp [smulCommutator_add]

/-- On the diagonal, the commutator symbol is the `m`-th power of the commutator with `f`. -/
theorem commutatorSymbol_const_apply {m : ℕ} (D : differentialOperators R A M N m) (f : A)
    (x : M) :
    commutatorSymbol R A M N m D (fun _ ↦ f) x = (smulCommutator R f ^ m) (D : M →ₗ[R] N) x := by
  simp

/-- Composition multiplies commutator symbols on the diagonal: for `P` of order at most `m` and
`Q` of order at most `k`, the commutator symbol of `P ∘ Q` at `f` is `(m + k).choose m` times the
composition of the commutator symbols at `f`. When `(m + k)!` is invertible in `A`, dividing by
factorials shows that principal symbols multiply. -/
theorem commutatorSymbol_comp_const {m k : ℕ} (P : differentialOperators R A N O m)
    (Q : differentialOperators R A M N k) (f : A) :
    commutatorSymbol R A M O (m + k)
        ⟨(P : N →ₗ[R] O) ∘ₗ (Q : M →ₗ[R] N), comp_mem_differentialOperators P.property Q.property⟩
        (fun _ ↦ f) =
      (m + k).choose m •
        (commutatorSymbol R A N O m P fun _ ↦ f) ∘ₗ (commutatorSymbol R A M N k Q fun _ ↦ f) := by
  ext x
  simp only [commutatorSymbol_const_apply, smulCommutator_pow_comp_of_mem P.property Q.property,
    LinearMap.smul_apply, LinearMap.comp_apply]

/-- The commutator symbol of an operator `D : A →ₗ[R] M` of order at most one at `f` is
multiplication by `D f - f • D 1`, the value at `f` of the derivation part of `D`. -/
theorem commutatorSymbol_one_apply (D : differentialOperators R A A N 1) (f g : A) :
    commutatorSymbol R A A N 1 D ![f] g =
      g • ((D : A →ₗ[R] N) f - f • (D : A →ₗ[R] N) 1) := by
  have h := congr($(smulCommutator_eq_zero_of_mem_differentialOperators_zero
    (smulCommutator_mem_differentialOperators D.property f) g) 1)
  simp only [smulCommutator_apply_apply, smul_eq_mul, mul_one, LinearMap.zero_apply] at h
  simp only [commutatorSymbol_apply_apply, List.ofFn_succ, Matrix.cons_val_zero,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, smulCommutator_apply_apply,
    smul_eq_mul, smul_sub]
  rw [sub_eq_zero, sub_eq_iff_eq_add] at h
  rw [h, smul_sub]
  abel

/-- The commutator symbol of a derivation `δ` at `f` is multiplication by `δ f`. -/
theorem _root_.Derivation.commutatorSymbol_derivation (δ : Derivation R A N) (f g : A) :
    commutatorSymbol R A A N 1 ⟨δ, δ.mem_differentialOperators_one⟩ ![f] g = g • δ f := by
  rw [commutatorSymbol_one_apply]
  simp

end CommSemiring

/-! ### Naturality under intertwining semilinear maps -/

section Intertwining

variable {R A B M N M' N' : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [AddCommMonoid M'] [Module B M'] [Module R M'] [IsScalarTower R B M']
  [AddCommGroup N'] [Module B N'] [Module R N'] [IsScalarTower R B N']
  {φ : A →+* B} (f : M →ₛₗ[φ] M') (g : N →ₛₗ[φ] N')

end Intertwining

/-! ### Sandwiching between linear maps -/

section Sandwich

variable {R A M N M' N' : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [AddCommMonoid M'] [Module A M'] [Module R M'] [IsScalarTower R A M']
  [AddCommGroup N'] [Module A N'] [Module R N'] [IsScalarTower R A N']

end Sandwich

/-! ### Transport along algebra isomorphisms -/

section Conj

variable {R A B : Type*} [CommSemiring R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (e : A ≃ₐ[R] B)

end Conj

/-! ### Descent to the cotangent module of an ideal -/

section Cotangent

variable {R : Type*} {A M N O : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [AddCommGroup O] [Module A O] [Module R O] [IsScalarTower R A O]
  {I : Ideal A}

/-- Modulo `I`, the commutator symbol vanishes when one entry lies in `I ^ 2`. -/
theorem commutatorSymbol_update_apply_mem_smul_top {m : ℕ} (D : differentialOperators R A M N m)
    (a : Fin m → A) (i : Fin m) {c : A} (hc : c ∈ I ^ 2) (x : M) :
    commutatorSymbol R A M N m D (update a i c) x ∈ I • (⊤ : Submodule A N) := by
  rw [pow_two] at hc
  refine Submodule.mul_induction_on
    (C := fun c ↦ commutatorSymbol R A M N m D (update a i c) x ∈ I • (⊤ : Submodule A N)) hc
    (fun f hf g hg ↦ ?_) fun y z hy hz ↦ ?_
  · rw [commutatorSymbol_update_mul]
    exact add_mem (Submodule.smul_mem_smul hf Submodule.mem_top)
      (Submodule.smul_mem_smul hg Submodule.mem_top)
  · simp only [MultilinearMap.map_update_add, LinearMap.add_apply]
    exact add_mem hy hz

/-- Modulo `I`, the commutator symbol depends only on its entries modulo `I ^ 2`. -/
theorem commutatorSymbol_apply_sub_mem_smul_top {m : ℕ} (D : differentialOperators R A M N m)
    {a b : Fin m → A} (h : ∀ i, a i - b i ∈ I ^ 2) (x : M) :
    commutatorSymbol R A M N m D a x - commutatorSymbol R A M N m D b x ∈
      I • (⊤ : Submodule A N) := by
  -- Telescope from `b` to `a` one slot at a time.
  have h' := (commutatorSymbol R A M N m D).map_sub_map_piecewise a b Finset.univ
  rw [Finset.piecewise_univ] at h'
  rw [← LinearMap.sub_apply, h', LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  convert commutatorSymbol_update_apply_mem_smul_top D (fun j ↦ if j < i then a j else b j) i
    (h i) x using 3
  ext j
  rcases lt_trichotomy j i with hj | rfl | hj
  · simp [hj, hj.ne]
  · simp
  · simp [hj.not_gt, hj.ne, hj.ne']

end Cotangent

/-! ### The second derivative on polynomials -/

end TauCeti
