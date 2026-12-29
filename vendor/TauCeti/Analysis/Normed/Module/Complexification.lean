/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Complexification.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import TauCeti.LinearAlgebra.Complex.Complexification
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The complexification of a real seminormed space

For a real normed space `X`, the complexification `X_ℂ = X ⊕ i X` is the complex vector space of
formal sums `x + i y` with `x y : X`, where `(a + b i) • (x + i y) = (a x - b y) + i (b x + a y)`
(its algebraic structure is in `TauCeti.LinearAlgebra.Complex.Complexification`).
It is the standard device for applying complex-analytic spectral theory to operators on a real
Banach space: a bounded real operator `T` extends to the complex-linear operator
`T_ℂ (x + i y) = T x + i T y`.

There are many equivalent complex norms on `X_ℂ`; this file uses the *Taylor norm*

`‖z‖ = ⨆ w ∈ 𝕋, ‖Re (w • z)‖`,

that is, `‖x + i y‖ = sup_θ ‖cos θ • x - sin θ • y‖`.  With this norm the passage from `X` to
`X_ℂ` loses no constants:

* the embedding `x ↦ x + i 0` is an isometry (`TauCeti.Complexification.norm_ofReal`);
* the real and imaginary parts are bounded by the norm, and the norm by their sum
  (`norm_re_le`, `norm_im_le`, `norm_le_norm_re_add_norm_im`), so `X_ℂ` carries the product
  topology and is complete whenever `X` is;
* the complexification of a bounded operator has the same operator norm
  (`ContinuousLinearMap.norm_complexify`).

Together with `ContinuousLinearMap.complexify_comp`, the last point means that an operator-norm
estimate for real operators, such as a growth bound `‖S t‖ ≤ M e^{ω t}` for a family of operators
or a bound `‖Rⁿ‖ ≤ C` on the powers of one operator, holds verbatim for their complexifications.
(On a real Hilbert space the Taylor norm is in general not the Hilbert norm `√(‖x‖² + ‖y‖²)`; the
two are equivalent.)

The construction, estimates, product equivalence, and extension of bounded operators also work
for real seminormed spaces, giving a Taylor seminorm. Definiteness is needed only to obtain the
`NormedAddCommGroup` instance from this seminormed structure.

## Main declarations

* `TauCeti.Complexification.norm_le_iff`: the characterization of the Taylor seminorm by bounds
  on the real parts of rotations.
* `TauCeti.Complexification.instNormedSpace`, `TauCeti.Complexification.instCompleteSpace`: the
  complex seminormed space structure, complete when `X` is, and continuous conjugation
  `TauCeti.Complexification.conjCLE`, also as the real-linear map
  `TauCeti.Complexification.conjCLM`.
* `TauCeti.Complexification.equivProd`: `X_ℂ` is real-linearly homeomorphic to `X × X`.
* `TauCeti.Complexification.equivPi`: the complexification of `ι → ℝ` is complex-linearly
  homeomorphic to `ι → ℂ`.
* `TauCeti.Complexification.continuousLinearMapEquiv`: complexification of real continuous Hom
  agrees with complex Hom between complexifications (the bounded counterpart of
  `TauCeti.Complexification.linearMapEquiv`, to which it reduces on underlying linear maps:
  `TauCeti.Complexification.coe_continuousLinearMapEquiv_apply`).
* `ContinuousLinearMap.complexify` and `ContinuousLinearEquiv.complexify`: the complex-linear
  extension of bounded real operators and equivalences, with
  `ContinuousLinearMap.norm_complexify` and the continuous algebra homomorphism
  `ContinuousLinearMap.complexifyAlgHom` (`ContinuousLinearMap.continuous_complexifyAlgHom`).
  The underlying linear map is `LinearMap.complexify` (`ContinuousLinearMap.coe_complexify`),
  so `T.complexify` is the unique complex-linear extension of `T`
  (`ContinuousLinearMap.eq_complexify_iff`) and has finite rank exactly when `T` does
  (`LinearMap.hasFiniteRange_complexify_iff`).

## References

* G. A. Muñoz, Y. Sarantopoulos, A. Tonge, *Complexifications of real Banach spaces,
  polynomials and multilinear maps*, Studia Math. 134 (1999), 1–33.
-/

public section

noncomputable section

open Set

namespace TauCeti

namespace Complexification

section Norm

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Taylor seminorm `‖z‖ = ⨆ w ∈ 𝕋, ‖Re (w • z)‖` on the complexification. -/
instance : Norm (Complexification X) := ⟨fun z ↦ ⨆ w : Circle, ‖((w : ℂ) • z).re‖⟩

/-- The real part of a scalar multiple is controlled by the two components. -/
private theorem norm_smul_re_le_aux (c : ℂ) (z : Complexification X) :
    ‖(c • z).re‖ ≤ ‖c‖ * (‖z.re‖ + ‖z.im‖) := by
  rw [smul_re, mul_add]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul] <;>
    gcongr <;> simp [Complex.abs_re_le_norm, Complex.abs_im_le_norm]

private theorem bddAbove_range_norm_smul_re (z : Complexification X) :
    BddAbove (range fun w : Circle ↦ ‖((w : ℂ) • z).re‖) :=
  ⟨‖z.re‖ + ‖z.im‖, by
    rintro _ ⟨w, rfl⟩
    simpa using norm_smul_re_le_aux (w : ℂ) z⟩

/-- The seminorm of the real part of every rotation is bounded by the Taylor seminorm. -/
theorem norm_circle_smul_re_le (w : Circle) (z : Complexification X) :
    ‖((w : ℂ) • z).re‖ ≤ ‖z‖ :=
  le_ciSup (bddAbove_range_norm_smul_re z) w

/-- The Taylor seminorm is the least bound on the real parts of all rotations. -/
theorem norm_le_iff {z : Complexification X} {r : ℝ} :
    ‖z‖ ≤ r ↔ ∀ w : Circle, ‖((w : ℂ) • z).re‖ ≤ r :=
  ciSup_le_iff (bddAbove_range_norm_smul_re z)

/-- The seminorm of the real part is at most the Taylor seminorm. -/
theorem norm_re_le (z : Complexification X) : ‖z.re‖ ≤ ‖z‖ := by
  simpa using norm_circle_smul_re_le 1 z

/-- The seminorm of the imaginary part is at most the Taylor seminorm. -/
theorem norm_im_le (z : Complexification X) : ‖z.im‖ ≤ ‖z‖ := by
  simpa using norm_circle_smul_re_le ⟨-Complex.I, by simp [Submonoid.unitSphere]⟩ z

/-- The Taylor seminorm is at most the sum of the seminorms of the two components. -/
theorem norm_le_norm_re_add_norm_im (z : Complexification X) : ‖z‖ ≤ ‖z.re‖ + ‖z.im‖ :=
  norm_le_iff.2 fun w ↦ by simpa using norm_smul_re_le_aux (w : ℂ) z

/-- The seminorm of the real part of a complex multiple is bounded by the scalar norm times
the Taylor seminorm. -/
theorem norm_smul_re_le (c : ℂ) (z : Complexification X) : ‖(c • z).re‖ ≤ ‖c‖ * ‖z‖ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  -- Write `c = ‖c‖ • u` with `u = normalize c` on the unit circle.
  let u : Circle := ⟨NormedSpace.normalize c, by
    simpa [Submonoid.unitSphere] using NormedSpace.norm_normalize hc⟩
  have hu : (u : ℂ) = NormedSpace.normalize c := rfl
  have hcu : c • z = ‖c‖ • ((u : ℂ) • z) := by
    rw [hu, ← smul_assoc, NormedSpace.norm_smul_normalize]
  rw [hcu, real_smul_re, norm_smul, norm_norm]
  gcongr
  exact norm_circle_smul_re_le u z

private theorem norm_nonneg' (z : Complexification X) : 0 ≤ ‖z‖ :=
  (norm_nonneg z.re).trans (norm_re_le z)

@[simp]
theorem norm_ofReal (x : X) : ‖ofReal x‖ = ‖x‖ :=
  le_antisymm ((norm_le_norm_re_add_norm_im _).trans (by simp)) (by
    simpa using norm_re_le (ofReal x))

/-- The Taylor seminorm satisfies the axioms of a complex seminormed space. -/
private theorem seminormedSpaceCore : SeminormedSpace.Core ℂ (Complexification X) where
  norm_nonneg := norm_nonneg'
  norm_smul c z := by
    have hle : ∀ (c : ℂ) (z : Complexification X), ‖c • z‖ ≤ ‖c‖ * ‖z‖ := fun c z ↦
      norm_le_iff.2 fun w ↦ by
        rw [smul_smul]
        simpa using norm_smul_re_le ((w : ℂ) * c) z
    refine le_antisymm (hle c z) ?_
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using norm_nonneg' (0 : Complexification X)
    calc ‖c‖ * ‖z‖ = ‖c‖ * ‖c⁻¹ • c • z‖ := by rw [inv_smul_smul₀ hc]
      _ ≤ ‖c‖ * (‖c⁻¹‖ * ‖c • z‖) := by gcongr; exact hle _ _
      _ = ‖c • z‖ := by rw [norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hc)]
  norm_triangle z w := norm_le_iff.2 fun u ↦ by
    rw [smul_add, add_re]
    exact (norm_add_le _ _).trans (add_le_add (norm_circle_smul_re_le u z)
      (norm_circle_smul_re_le u w))

/-- The seminormed additive group structure of the Taylor seminorm. -/
instance instSeminormedAddCommGroup : SeminormedAddCommGroup (Complexification X) :=
  SeminormedAddCommGroup.ofCore (𝕜 := ℂ) (by exact seminormedSpaceCore)

/-- The complexification carries the complex seminormed space structure from its Taylor seminorm. -/
instance instNormedSpace : NormedSpace ℂ (Complexification X) where
  norm_smul_le c z := by exact (seminormedSpaceCore.norm_smul c z).le

variable (X)

/-- The real part, as a bounded real-linear map of norm at most one. -/
def reCLM : Complexification X →L[ℝ] X :=
  (reLm X).mkContinuous 1 fun z ↦ by simpa using norm_re_le z

/-- The imaginary part, as a bounded real-linear map of norm at most one. -/
def imCLM : Complexification X →L[ℝ] X :=
  (imLm X).mkContinuous 1 fun z ↦ by simpa using norm_im_le z

/-- The underlying linear map of `reCLM` is `reLm`. -/
@[simp, norm_cast] theorem coe_reCLM : (reCLM X : Complexification X →ₗ[ℝ] X) = reLm X := (rfl)

/-- The underlying linear map of `imCLM` is `imLm`. -/
@[simp, norm_cast] theorem coe_imCLM : (imCLM X : Complexification X →ₗ[ℝ] X) = imLm X := (rfl)

variable {X}

@[simp] theorem reCLM_apply (z : Complexification X) : reCLM X z = z.re := by
  rw [← ContinuousLinearMap.coe_coe, coe_reCLM, reLm_apply]
@[simp] theorem imCLM_apply (z : Complexification X) : imCLM X z = z.im := by
  rw [← ContinuousLinearMap.coe_coe, coe_imCLM, imLm_apply]

variable (X)

/-- The complexification is real-linearly homeomorphic to `X × X` via `z ↦ (re z, im z)`. -/
def equivProd : Complexification X ≃L[ℝ] X × X :=
  (equivProdLm X).toContinuousLinearEquivOfBounds 1 2
    (fun z ↦ by simpa using ⟨norm_re_le z, norm_im_le z⟩)
    (fun p ↦ (norm_le_norm_re_add_norm_im ((equivProdLm X).symm p)).trans <| by
      simpa [two_mul] using add_le_add (norm_fst_le p) (norm_snd_le p))

/-- The underlying linear equivalence of `equivProd` is `equivProdLm`. -/
@[simp] theorem toLinearEquiv_equivProd : (equivProd X).toLinearEquiv = equivProdLm X := (rfl)

variable {X}

@[simp]
theorem equivProd_symm_apply (p : X × X) : (equivProd X).symm p = ⟨p.1, p.2⟩ := by
  rw [← ContinuousLinearEquiv.coe_symm_toLinearEquiv, toLinearEquiv_equivProd,
    equivProdLm_symm_apply]

end Norm

/-- The Taylor seminorm is a norm when the original real seminorm is a norm. -/
instance instNormedAddCommGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (Complexification X) where
  eq_of_dist_eq_zero {z w} h := by
    rw [dist_eq_norm] at h
    ext
    · exact sub_eq_zero.1 (norm_le_zero_iff.1 (h ▸ norm_re_le (z - w)))
    · exact sub_eq_zero.1 (norm_le_zero_iff.1 (h ▸ norm_im_le (z - w)))

variable (ι : Type*) [Fintype ι]

variable {ι}

end Complexification

end TauCeti

namespace ContinuousLinearMap

open TauCeti TauCeti.Complexification

variable {X Y Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y]
  [NormedSpace ℝ Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The complexification `T_ℂ (x + i y) = T x + i T y` of a bounded real operator, a bounded
complex-linear operator. -/
def complexify (T : X →L[ℝ] Y) : Complexification X →L[ℂ] Complexification Y :=
  (T : X →ₗ[ℝ] Y).complexify.mkContinuous ‖T‖ fun z ↦
    norm_le_iff.2 fun w ↦ by
      -- `T` commutes with rotations: the real part of `w • T_ℂ z` is `T (w • z).re`.
      have hre : ((w : ℂ) • (T : X →ₗ[ℝ] Y).complexify z).re = T ((w : ℂ) • z).re := by
        simp
      rw [hre]
      exact (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_circle_smul_re_le w z) (norm_nonneg T))

/-- The underlying linear map of `T.complexify` is the complexification of `T` as a linear map. -/
@[simp, norm_cast]
theorem coe_complexify (T : X →L[ℝ] Y) :
    (T.complexify : Complexification X →ₗ[ℂ] Complexification Y) =
      (T : X →ₗ[ℝ] Y).complexify := (rfl)

@[simp]
theorem complexify_apply_re (T : X →L[ℝ] Y) (z : Complexification X) :
    (T.complexify z).re = T z.re := by
  simpa only [← coe_complexify, coe_coe] using (T : X →ₗ[ℝ] Y).complexify_apply_re z

@[simp]
theorem complexify_apply_im (T : X →L[ℝ] Y) (z : Complexification X) :
    (T.complexify z).im = T z.im := by
  simpa only [← coe_complexify, coe_coe] using (T : X →ₗ[ℝ] Y).complexify_apply_im z

@[simp]
theorem complexify_ofReal (T : X →L[ℝ] Y) (x : X) :
    T.complexify (ofReal x) = ofReal (T x) := by
  simpa only [← coe_complexify, coe_coe] using (T : X →ₗ[ℝ] Y).complexify_ofReal x

/-- Complexification preserves the operator norm. -/
@[simp]
theorem norm_complexify (T : X →L[ℝ] Y) : ‖T.complexify‖ = ‖T‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _) ?_
  refine T.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
  simpa using T.complexify.le_opNorm (ofReal x)

/-- Complexification of bounded operators is additive. -/
@[simp]
theorem complexify_add (S T : X →L[ℝ] Y) : (S + T).complexify = S.complexify + T.complexify :=
  coe_injective <| by simp only [coe_complexify, toLinearMap_add, LinearMap.complexify_add]

/-- Complexification of bounded operators commutes with real scalar multiplication. -/
@[simp]
theorem complexify_smul (r : ℝ) (T : X →L[ℝ] Y) : (r • T).complexify = r • T.complexify :=
  coe_injective <| by simp only [coe_complexify, toLinearMap_smul, LinearMap.complexify_smul]

variable (X Y)

/-- Complexification of bounded operators, as a real-linear isometry. -/
def complexifyₗᵢ : (X →L[ℝ] Y) →ₗᵢ[ℝ] (Complexification X →L[ℂ] Complexification Y) where
  toFun := complexify
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  norm_map' := norm_complexify

variable {X Y}

@[simp]
theorem complexifyₗᵢ_apply (T : X →L[ℝ] Y) : complexifyₗᵢ X Y T = T.complexify := (rfl)

end ContinuousLinearMap

namespace TauCeti.Complexification

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

end TauCeti.Complexification

namespace ContinuousLinearEquiv

open TauCeti

variable {X Y Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]

end ContinuousLinearEquiv

namespace TauCeti.Complexification

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

end TauCeti.Complexification
