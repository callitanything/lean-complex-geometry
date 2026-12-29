/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
-- Modified copy of TauCeti/Geometry/Manifold/Algebra/ComplexSmoothFunctions.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Complex-valued smooth functions on real manifolds

Complex-valued functions on a real manifold are real smooth maps, not holomorphic maps.
This file equips their native `ContMDiffMap` carrier with the complex algebra structure
induced by constant functions. The native real scalar action agrees with restriction of
scalars. Real and imaginary parts identify this real vector space with a pair of real
function spaces, so complex-linear maps out of it are determined on real-valued functions
(`ContMDiffMap.linearMap_ext_ofReal`), a real-linear map between real-valued functions
complexifies to a complex-linear map between complex-valued ones
(`ContMDiffMap.complexifyLinearMap`), and conjugation is a real algebra involution. Conjugating
the input and output of a complex-linear map, `f ↦ conj (P (conj f))`, gives a complex-linear map
(`ContMDiffMap.intrinsicConj`); it fixes exactly the complexifications of real-linear maps
(`ContMDiffMap.intrinsicConj_eq_self_iff`), so every complex-linear map `P` is `A + i B` with `A`
and `B` complexifications
(`ContMDiffMap.exists_complexifyLinearMap_add_I_smul_complexifyLinearMap_eq`), namely of
`u ↦ Re (P u)` and `u ↦ Im (P u)` on real-valued functions
(`ContMDiffMap.complexifyLinearMap_re_comp_add_I_smul_complexifyLinearMap_im_comp`).
Differentiation commutes with real and imaginary parts at every nonzero differentiability
order. Precomposition with a smooth map is a complex algebra homomorphism
(`ContMDiffMap.compRightComplexAlgHom`), used to pull back complex-valued differential data.
For a diffeomorphism it is a complex algebra isomorphism (`Diffeomorph.compRightComplexAlgEquiv`),
and conjugating by it carries the complex-linear operators on the functions on one manifold to
those on the other (`Diffeomorph.pushforwardOperator`), functorially in the diffeomorphism. An
operator is invariant under the pushforward along a self-diffeomorphism exactly when it commutes
with precomposition by it (`Diffeomorph.pushforwardOperator_eq_self_iff`).
The complexification of an operator that does not enlarge supports does not enlarge supports
either (`ContMDiffMap.tsupport_complexifyLinearMap_apply_subset`).

The constructions use Mathlib's pointwise smooth-function ring, `compLeftRingHom`, and
its continuous real-linear maps `Complex.reCLM`, `Complex.imCLM`, `Complex.ofRealCLM`
and `Complex.conjCLE`. No dimension or boundary assumptions are needed.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

/-- Complex multiplication and addition are smooth over the real numbers. -/
instance realComplexContMDiffRing {n : ℕ∞ω} : ContMDiffRing 𝓘(ℝ, ℂ) n ℂ where
  toContMDiffAdd := instContMDiffAddSelf
  contMDiff_mul := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- Constant complex functions on a real manifold, as a ring homomorphism. -/
def complexSmoothConstants : ℂ →+* C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun := ContMDiffMap.const
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

/-- The complex algebra of real-smooth complex-valued functions, via constants. -/
instance complexSmoothFunctionsAlgebra : Algebra ℂ C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  complexSmoothConstants.toAlgebra

end TauCeti

namespace ContMDiffMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

@[simp]
theorem complex_smul_apply (z : ℂ) (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    (z • f) x = z * f x := by
  rfl

section Pullback

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]

end Pullback

/-- Restricting complex scalars recovers the native real scalar action. -/
instance complexSmoothFunctions_isScalarTower :
    IsScalarTower ℝ ℂ C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ where
  smul_assoc r z f := by
    ext x
    simp [mul_assoc]

/-- Real part of a complex-valued real-smooth function, as a real-linear map. -/
def re : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℝ] C^n⟮I, M; ℝ⟯ where
  toFun f := ⟨fun x ↦ (f x).re, Complex.reCLM.contMDiff.comp f.contMDiff⟩
  map_add' f g := by ext x; exact Complex.add_re (f x) (g x)
  map_smul' r f := by ext x; exact Complex.smul_re r (f x)

/-- Imaginary part of a complex-valued real-smooth function, as a real-linear map. -/
def im : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℝ] C^n⟮I, M; ℝ⟯ where
  toFun f := ⟨fun x ↦ (f x).im, Complex.imCLM.contMDiff.comp f.contMDiff⟩
  map_add' f g := by ext x; exact Complex.add_im (f x) (g x)
  map_smul' r f := by ext x; exact Complex.smul_im r (f x)

@[simp]
theorem re_apply (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) : f.re x = (f x).re := by
  rfl

@[simp]
theorem im_apply (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) : f.im x = (f x).im := by
  rfl

/-- Inclusion of real-valued smooth functions into complex-valued ones as a real algebra map. -/
def ofReal : C^n⟮I, M; ℝ⟯ →ₐ[ℝ] C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toRingHom := compLeftRingHom I M Complex.ofRealHom Complex.ofRealCLM.contMDiff
  commutes' _ := by ext; rfl

@[simp]
theorem ofReal_apply (f : C^n⟮I, M; ℝ⟯) (x : M) :
    ofReal f x = (f x : ℂ) := by
  rfl

@[simp]
theorem ofReal_re (f : C^n⟮I, M; ℝ⟯) : (ofReal f).re = f := by
  ext x
  simp

@[simp]
theorem ofReal_im (f : C^n⟮I, M; ℝ⟯) : (ofReal f).im = 0 := by
  ext x
  simp

/-- Real part of the product of a real-valued and a complex-valued smooth function. -/
@[simp]
theorem re_ofReal_mul (f : C^n⟮I, M; ℝ⟯) (g : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (ofReal f * g).re = f * g.re := by
  ext x
  simp

/-- Imaginary part of the product of a real-valued and a complex-valued smooth function. -/
@[simp]
theorem im_ofReal_mul (f : C^n⟮I, M; ℝ⟯) (g : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (ofReal f * g).im = f * g.im := by
  ext x
  simp

/-- **Splitting by a partition of unity on a set.** If real-valued smooth functions `ρ i` add up
to `1` on a set `K`, then a complex-valued smooth function `g` agrees on `K` with the sum of the
products `ρ i · g`. -/
theorem eqOn_sum_mulLeft_ofReal {ι : Type*} (s : Finset ι) (ρ : ι → C^n⟮I, M; ℝ⟯) {K : Set M}
    (g : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (hρ : ∀ x ∈ K, ∑ i ∈ s, ρ i x = 1) :
    Set.EqOn g ⇑(∑ i ∈ s, LinearMap.mulLeft ℂ (ofReal (ρ i)) g) K := by
  intro x hx
  simp only [coe_sum, Finset.sum_apply, LinearMap.mulLeft_apply, coe_mul, Pi.mul_apply,
    ofReal_apply, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, hρ x hx, Complex.ofReal_one, one_mul]

/-- **Splitting by a partition of unity.** If real-valued smooth functions `ρ i` add up to `1` on a
set `K` containing the support of a complex-valued smooth function `g`, then `g` is the sum of the
products `ρ i · g`. -/
theorem eq_sum_mulLeft_ofReal {ι : Type*} (s : Finset ι) (ρ : ι → C^n⟮I, M; ℝ⟯) {K : Set M}
    {g : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : Function.support g ⊆ K)
    (hρ : ∀ x ∈ K, ∑ i ∈ s, ρ i x = 1) :
    g = ∑ i ∈ s, LinearMap.mulLeft ℂ (ofReal (ρ i)) g := by
  ext x
  by_cases hx : x ∈ K
  · exact eqOn_sum_mulLeft_ofReal s ρ g hρ hx
  · simp [Function.notMem_support.1 fun h ↦ hx (hg h)]

/-- Real and imaginary parts reconstruct the original smooth function. -/
theorem ofReal_re_add_I_smul_im (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ofReal f.re + Complex.I • ofReal f.im = f := by
  ext x
  simpa [mul_comm] using Complex.re_add_im (f x)

/-- A complex-linear map out of complex-valued smooth functions is determined by its values on
real-valued functions. -/
theorem linearMap_ext_ofReal {N : Type*} [AddCommMonoid N] [Module ℂ N]
    {φ ψ : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] N} (h : ∀ u : C^n⟮I, M; ℝ⟯, φ (ofReal u) = ψ (ofReal u)) :
    φ = ψ := by
  ext f
  rw [← ofReal_re_add_I_smul_im f, map_add, map_add, map_smul, map_smul, h, h]

/-- Real part of a product of complex-valued smooth functions. -/
theorem mul_re (f g : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (f * g).re = f.re * g.re - f.im * g.im := by
  ext x
  simp [Complex.mul_re]

/-- Imaginary part of a product of complex-valued smooth functions. -/
theorem mul_im (f g : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (f * g).im = f.re * g.im + f.im * g.re := by
  ext x
  simp [Complex.mul_im]

/-- Real part of a complex scalar multiple of a smooth function. -/
@[simp]
theorem complex_smul_re (z : ℂ) (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (z • f).re = z.re • f.re - z.im • f.im := by
  ext x
  simp [Complex.mul_re]

/-- Imaginary part of a complex scalar multiple of a smooth function. -/
@[simp]
theorem complex_smul_im (z : ℂ) (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    (z • f).im = z.re • f.im + z.im • f.re := by
  ext x
  simp [Complex.mul_im]

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]

/-- The complexification of a real-linear map `D` between real-valued smooth functions: the
complex-linear map acting by `D` on real and imaginary parts, `D (u + i v) = D u + i D v`. -/
def complexifyLinearMap :
    (C^n⟮I, M; ℝ⟯ →ₗ[ℝ] C^n⟮J, N; ℝ⟯) →ₗ[ℝ]
      C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^n⟮J, N; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun D :=
    { toFun f := ofReal (D f.re) + Complex.I • ofReal (D f.im)
      map_add' f g := by
        simp only [map_add, smul_add]
        abel
      map_smul' z f := by
        ext x
        apply Complex.ext <;> simp <;> ring }
  map_add' D₁ D₂ := by
    ext f x
    apply Complex.ext <;> simp
  map_smul' r D := by
    ext f x
    apply Complex.ext <;> simp

/-- The complexification of `D` acts on `f` through the real and imaginary parts of `f`. -/
@[simp]
theorem complexifyLinearMap_apply (D : C^n⟮I, M; ℝ⟯ →ₗ[ℝ] C^n⟮J, N; ℝ⟯)
    (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    complexifyLinearMap D f = ofReal (D f.re) + Complex.I • ofReal (D f.im) :=
  (rfl)

/-- The complexification of `D` extends `D` from real to complex functions. -/
theorem complexifyLinearMap_ofReal (D : C^n⟮I, M; ℝ⟯ →ₗ[ℝ] C^n⟮J, N; ℝ⟯) (u : C^n⟮I, M; ℝ⟯) :
    complexifyLinearMap D (ofReal u) = ofReal (D u) := by
  ext x
  simp

/-- **The complexification of a local operator is local.** If `D g` vanishes at `x` whenever the
real-valued function `g` vanishes near `x`, then `complexifyLinearMap D f` vanishes at `x` whenever
the complex-valued function `f` vanishes near `x`. -/
theorem complexifyLinearMap_apply_eq_zero {D : C^n⟮I, M; ℝ⟯ →ₗ[ℝ] C^n⟮I, M; ℝ⟯} {x : M}
    (hD : ∀ g : C^n⟮I, M; ℝ⟯, (∀ᶠ y in nhds x, g y = 0) → D g x = 0)
    {f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : ∀ᶠ y in nhds x, f y = 0) :
    complexifyLinearMap D f x = 0 := by
  simp [hD f.re (hf.mono fun y hy ↦ by simp [hy]), hD f.im (hf.mono fun y hy ↦ by simp [hy])]

/-- **Real and imaginary parts of an operator, explicitly.** Every complex-linear map `P` between
complex-valued smooth functions is `A + i B` for the complexifications of the real-linear maps
`A u = Re (P u)` and `B u = Im (P u)` on real-valued functions `u`. -/
theorem complexifyLinearMap_re_comp_add_I_smul_complexifyLinearMap_im_comp
    (P : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^n⟮J, N; 𝓘(ℝ, ℂ), ℂ⟯) :
    complexifyLinearMap (re ∘ₗ P.restrictScalars ℝ ∘ₗ ofReal.toLinearMap) +
      Complex.I • complexifyLinearMap (im ∘ₗ P.restrictScalars ℝ ∘ₗ ofReal.toLinearMap) = P :=
  linearMap_ext_ofReal fun u ↦ by
    simpa [complexifyLinearMap_ofReal] using ofReal_re_add_I_smul_im (P (ofReal u))

variable {U V : TopologicalSpace.Opens M}

end ContMDiffMap

namespace Diffeomorph

open ContMDiffMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]

end Diffeomorph
