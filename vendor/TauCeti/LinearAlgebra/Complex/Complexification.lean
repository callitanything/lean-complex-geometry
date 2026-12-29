/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Complex/Complexification.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.LinearAlgebra.Complex.Conjugation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Determinant

/-!
# The complexification of a real vector space

For a real vector space `X`, the complexification `X_ℂ = X ⊕ i X` is the complex vector space of
formal sums `x + i y` with `x y : X`, where `(a + b i) • (x + i y) = (a x - b y) + i (b x + a y)`.
A real-linear map `T` extends to the complex-linear map `T_ℂ (x + i y) = T x + i T y`.

This file contains the purely algebraic part of the construction. The Taylor seminorm on `X_ℂ`
for a real seminormed space `X`, and the complexification of bounded operators, are in
`TauCeti.Analysis.Normed.Module.Complexification`.

## Main declarations

* `TauCeti.Complexification`: the complexification of a real vector space, with its complex
  module structure and conjugation `TauCeti.Complexification.conj`.
* `TauCeti.Complexification.ofReal`, `TauCeti.Complexification.re_add_I_smul_im`: the real
  embedding, and the decomposition `z = re z + i im z`; `TauCeti.Complexification.reLm`,
  `TauCeti.Complexification.imLm` and `TauCeti.Complexification.ofRealLm` are the real-linear
  real part, imaginary part and real embedding.
* `TauCeti.Complexification.equivProdLm`: `X_ℂ` is real-linearly equivalent to `X × X`, so it is
  finite-dimensional over `ℝ` when `X` is (`TauCeti.Complexification.instFiniteReal`).
* `TauCeti.Complexification.ext_ofReal`: complex-(semi)linear maps out of `X_ℂ` are determined on
  `X`.
* `LinearMap.complexify`: the complex-linear extension `T_ℂ` of a real-linear map `T`, the unique
  one (`LinearMap.eq_complexify_iff`); it is injective exactly when `T` is
  (`LinearMap.injective_complexify_iff`) and has finite rank exactly when `T` does
  (`LinearMap.hasFiniteRange_complexify_iff`); it commutes with conjugation
  (`LinearMap.conj_complexify`).
* `TauCeti.tensorEquivComplexification`: the algebraic isomorphism `ℂ ⊗[ℝ] W ≃ₗ[ℂ] W_ℂ`, which
  turns base change into complexification (`LinearMap.tensorEquivComplexification_baseChange`,
  `LinearMap.arrowCongr_tensorEquivComplexification_baseChange`),
  so the real embedding is a base change (`TauCeti.Complexification.isBaseChange`).
* `TauCeti.Complexification.linearMapEquiv`: the complexification of the real Hom space is the
  complex Hom space between complexifications, via the canonical map `LinearMap.tensorProduct`
  (`TauCeti.Complexification.linearMapEquiv_tensorEquivComplexification`).
* `TauCeti.Complexification.instFiniteComplex`, `TauCeti.Complexification.finrank_complex`: the
  complexification of a finite-dimensional real vector space is finite-dimensional over `ℂ`, of
  complex dimension the real dimension of the original space.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

/-- The complexification `X ⊕ i X` of a real vector space `X`: an element with real part `re` and
imaginary part `im` stands for the formal sum `re + i im`. -/
@[ext]
structure Complexification (X : Type*) where
  /-- The real part of an element of the complexification. -/
  re : X
  /-- The imaginary part of an element of the complexification. -/
  im : X

namespace Complexification

section Module

variable {X : Type*}

instance [Zero X] : Zero (Complexification X) := ⟨⟨0, 0⟩⟩

instance [Add X] : Add (Complexification X) := ⟨fun z w ↦ ⟨z.re + w.re, z.im + w.im⟩⟩

instance [Neg X] : Neg (Complexification X) := ⟨fun z ↦ ⟨-z.re, -z.im⟩⟩

instance [Sub X] : Sub (Complexification X) := ⟨fun z w ↦ ⟨z.re - w.re, z.im - w.im⟩⟩

instance [SMul ℕ X] : SMul ℕ (Complexification X) := ⟨fun n z ↦ ⟨n • z.re, n • z.im⟩⟩

instance [SMul ℤ X] : SMul ℤ (Complexification X) := ⟨fun n z ↦ ⟨n • z.re, n • z.im⟩⟩

@[simp] theorem zero_re [Zero X] : (0 : Complexification X).re = 0 := (rfl)
@[simp] theorem zero_im [Zero X] : (0 : Complexification X).im = 0 := (rfl)
@[simp] theorem add_re [Add X] (z w : Complexification X) : (z + w).re = z.re + w.re := (rfl)
@[simp] theorem add_im [Add X] (z w : Complexification X) : (z + w).im = z.im + w.im := (rfl)
@[simp] theorem neg_re [Neg X] (z : Complexification X) : (-z).re = -z.re := (rfl)

instance [AddCommGroup X] : AddCommGroup (Complexification X) :=
  Function.Injective.addCommGroup (fun z : Complexification X ↦ (z.re, z.im))
    (fun _ _ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Complexification.ext h.1 h.2)
    (rfl) (fun _ _ ↦ (rfl)) (fun _ ↦ (rfl)) (fun _ _ ↦ (rfl)) (fun _ _ ↦ (rfl))
    (fun _ _ ↦ (rfl))

/-- The embedding `x ↦ x + i 0` of a real vector space into its complexification. -/
def ofReal [Zero X] (x : X) : Complexification X := ⟨x, 0⟩

@[simp] theorem ofReal_re [Zero X] (x : X) : (ofReal x).re = x := (rfl)
@[simp] theorem ofReal_im [Zero X] (x : X) : (ofReal x).im = 0 := (rfl)

variable [AddCommGroup X] [Module ℝ X]

/-- Complex scalars act by `(a + b i) • (x + i y) = (a x - b y) + i (b x + a y)`. -/
instance : SMul ℂ (Complexification X) :=
  ⟨fun c z ↦ ⟨c.re • z.re - c.im • z.im, c.im • z.re + c.re • z.im⟩⟩

@[simp]
theorem smul_re (c : ℂ) (z : Complexification X) : (c • z).re = c.re • z.re - c.im • z.im :=
  (rfl)

@[simp]
theorem smul_im (c : ℂ) (z : Complexification X) : (c • z).im = c.im • z.re + c.re • z.im :=
  (rfl)

instance : Module ℂ (Complexification X) where
  one_smul z := by ext <;> simp
  mul_smul c d z := by ext <;> simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im] <;>
    module
  smul_zero c := by ext <;> simp
  smul_add c z w := by ext <;> simp only [smul_re, smul_im, add_re, add_im] <;> module
  add_smul c d z := by ext <;> simp only [smul_re, smul_im, add_re, add_im, Complex.add_re,
    Complex.add_im] <;> module
  zero_smul z := by ext <;> simp

/-- Real scalars act componentwise. -/
@[simp]
theorem real_smul_re (r : ℝ) (z : Complexification X) : (r • z).re = r • z.re := by
  simp [← Complex.coe_smul]

/-- Real scalars act componentwise. -/
@[simp]
theorem real_smul_im (r : ℝ) (z : Complexification X) : (r • z).im = r • z.im := by
  simp [← Complex.coe_smul]

variable (X) in
/-- The complexification is real-linearly equivalent to `X × X` via `z ↦ (re z, im z)`. -/
def equivProdLm : Complexification X ≃ₗ[ℝ] X × X where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := (rfl)
  map_smul' _ _ := by ext <;> simp
  left_inv _ := (rfl)
  right_inv _ := (rfl)

@[simp]
theorem equivProdLm_apply (z : Complexification X) : equivProdLm X z = (z.re, z.im) := (rfl)

@[simp]
theorem equivProdLm_symm_apply (p : X × X) : (equivProdLm X).symm p = ⟨p.1, p.2⟩ := (rfl)

variable (X)

/-- The real part, as a real-linear map: the first coordinate of `equivProdLm`. -/
def reLm : Complexification X →ₗ[ℝ] X := LinearMap.fst ℝ X X ∘ₗ (equivProdLm X).toLinearMap

/-- The imaginary part, as a real-linear map: the second coordinate of `equivProdLm`. -/
def imLm : Complexification X →ₗ[ℝ] X := LinearMap.snd ℝ X X ∘ₗ (equivProdLm X).toLinearMap

variable {X}

@[simp] theorem reLm_apply (z : Complexification X) : reLm X z = z.re := (rfl)
@[simp] theorem imLm_apply (z : Complexification X) : imLm X z = z.im := (rfl)

/-- The complexification of a finite-dimensional real vector space is finite-dimensional over
`ℝ`. -/
instance instFiniteReal [Module.Finite ℝ X] : Module.Finite ℝ (Complexification X) :=
  .equiv (equivProdLm X).symm

end Module

section
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

end

end Complexification

end TauCeti

namespace Module.Basis

open TauCeti
open scoped ComplexConjugate

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {κ : Type*}
  {b : Module.Basis κ ℂ (Complexification F)}

end Module.Basis

namespace TauCeti

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

variable (W) in
/-- The canonical `ℂ`-linear isomorphism `ℂ ⊗[ℝ] W ≃ₗ[ℂ] TauCeti.Complexification W` sending
`u` to `⟨realPart W u, imaginaryPart W u⟩` and `⟨x, y⟩` to `1 ⊗ₜ x + I ⊗ₜ y`: the real-linear
`TauCeti.complexificationLinearEquivProd W` followed by `(Complexification.equivProdLm W).symm`,
which is complex-linear. -/
def tensorEquivComplexification : ℂ ⊗[ℝ] W ≃ₗ[ℂ] Complexification W where
  __ := (complexificationLinearEquivProd W).trans (Complexification.equivProdLm W).symm
  map_smul' _ _ := by ext <;> simp [add_comm]

@[simp] theorem tensorEquivComplexification_re (u : ℂ ⊗[ℝ] W) :
    (tensorEquivComplexification W u).re = realPart W u := by
  simp [tensorEquivComplexification]
@[simp] theorem tensorEquivComplexification_im (u : ℂ ⊗[ℝ] W) :
    (tensorEquivComplexification W u).im = imaginaryPart W u := by
  simp [tensorEquivComplexification]
@[simp] theorem tensorEquivComplexification_tmul (c : ℂ) (w : W) :
    tensorEquivComplexification W (c ⊗ₜ[ℝ] w) = c • Complexification.ofReal w := by ext <;> simp
@[simp] theorem tensorEquivComplexification_symm_apply (z : Complexification W) :
    (tensorEquivComplexification W).symm z = 1 ⊗ₜ[ℝ] z.re + Complex.I ⊗ₜ[ℝ] z.im := by
  simp [tensorEquivComplexification]

/-- The complexification of a finite-dimensional real vector space is finite-dimensional over
`ℂ`. -/
instance Complexification.instFiniteComplex [Module.Finite ℝ W] :
    Module.Finite ℂ (Complexification W) :=
  .equiv (tensorEquivComplexification W)

/-- The complexification of a real vector space has complex dimension its real dimension. -/
@[simp] theorem Complexification.finrank_complex :
    Module.finrank ℂ (Complexification W) = Module.finrank ℝ W :=
  (tensorEquivComplexification W).finrank_eq.symm.trans Module.finrank_baseChange

end TauCeti

namespace LinearMap

open TauCeti TauCeti.Complexification

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- The complexification `T_ℂ (x + i y) = T x + i T y` of a real-linear map, a complex-linear
map: the base change `T.baseChange ℂ`, transported along `TauCeti.tensorEquivComplexification`. -/
def complexify (T : X →ₗ[ℝ] Y) : Complexification X →ₗ[ℂ] Complexification Y :=
  (tensorEquivComplexification Y).toLinearMap ∘ₗ T.baseChange ℂ ∘ₗ
    (tensorEquivComplexification X).symm.toLinearMap

@[simp]
theorem complexify_apply_re (T : X →ₗ[ℝ] Y) (z : Complexification X) :
    (T.complexify z).re = T z.re := by
  simp [complexify]

@[simp]
theorem complexify_apply_im (T : X →ₗ[ℝ] Y) (z : Complexification X) :
    (T.complexify z).im = T z.im := by
  simp [complexify]

@[simp]
theorem complexify_ofReal (T : X →ₗ[ℝ] Y) (x : X) :
    T.complexify (ofReal x) = ofReal (T x) := by
  ext <;> simp

/-- Complexification is additive. -/
@[simp]
theorem complexify_add (S T : X →ₗ[ℝ] Y) : (S + T).complexify = S.complexify + T.complexify := by
  simp [complexify, baseChange_add, add_comp, comp_add]

/-- Complexification commutes with real scalar multiplication. -/
@[simp]
theorem complexify_smul (r : ℝ) (T : X →ₗ[ℝ] Y) : (r • T).complexify = r • T.complexify := by
  simp [complexify, baseChange_smul, smul_comp, comp_smul]

end LinearMap

namespace TauCeti.Complexification

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

end TauCeti.Complexification
