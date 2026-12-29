/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/HomogeneousSymbol/Deriv.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Spatial and frequency derivatives of homogeneous symbols

Differentiating a homogeneous symbol `a : HomogeneousSymbol X E V W m` in a position direction `v`
preserves homogeneity of degree `m`, while differentiating in a frequency direction `w` lowers the
degree by `1`. This file defines these two directional derivatives as homogeneous symbols and
records their basic properties:

* `TauCeti.HomogeneousSymbol.spatialDeriv`: the derivative in a position direction `v`, of degree
  `m`;
* `TauCeti.HomogeneousSymbol.frequencyDeriv`: the derivative in a frequency direction `w`, of degree
  `m - 1`;
* linearity in both the symbol and the direction, and commutation with
  `TauCeti.HomogeneousSymbol.castDegree`;
* commutation with `TauCeti.HomogeneousSymbol.map` (`TauCeti.HomogeneousSymbol.spatialDeriv_map`,
  `TauCeti.HomogeneousSymbol.frequencyDeriv_map`);
* the product rule for `TauCeti.HomogeneousSymbol.comp`
  (`TauCeti.HomogeneousSymbol.spatialDeriv_comp`,
  `TauCeti.HomogeneousSymbol.frequencyDeriv_comp`).

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (1.17).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* R. B. Melrose, *Introduction to Microlocal Analysis*, Chapter 2.
-/

public section

open scoped ContDiff

namespace TauCeti

namespace HomogeneousSymbol

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m m' : ℝ}

/-! ### Spatial and frequency derivatives -/

section Deriv

variable (a : HomogeneousSymbol X E V W m)

/-- Differentiating the homogeneity relation: the derivative at `(x, t • ξ)` in the direction
`(u, t • w)` is `t ^ m` times the derivative at `(x, ξ)` in the direction `(u, w)`. -/
theorem fderiv_coefficient_smul {x : X} {ξ : E} {t : ℝ} (ht : 0 < t) (u : X) (w : E) :
    fderiv ℝ a.coefficient (x, t • ξ) (u, t • w) =
      t ^ m • fderiv ℝ a.coefficient (x, ξ) (u, w) := by
  -- Differentiate `a ∘ L = t ^ m • a` for the linear map `L (x, ξ) = (x, t • ξ)`.
  set L : (X × E) →L[ℝ] (X × E) :=
    (ContinuousLinearMap.id ℝ X).prodMap (t • ContinuousLinearMap.id ℝ E)
  have hL : ∀ p, L p = (p.1, t • p.2) := fun _ ↦ by simp [L, Prod.map]
  have hcomp : a.coefficient ∘ L = t ^ m • a.coefficient := by
    funext p
    simp [hL, a.homogeneous p.1 p.2 t ht]
  have key := congrArg (fun g ↦ fderiv ℝ g (x, ξ) (u, w)) hcomp
  -- At the zero frequency the coefficient need not be differentiable; then both sides vanish.
  by_cases hdiff : DifferentiableAt ℝ a.coefficient (x, ξ)
  swap
  · have hξ : ξ = 0 := by
      by_contra hξ
      exact hdiff (a.differentiableAt_coefficient (p := (x, ξ)) hξ)
    simp [hξ, fderiv_zero_of_not_differentiableAt (hξ ▸ hdiff)]
  have hd : DifferentiableAt ℝ a.coefficient (L (x, ξ)) := by
    rcases eq_or_ne ξ 0 with hξ | hξ
    · simpa [hL, hξ] using hdiff
    · exact a.differentiableAt_coefficient (p := (x, t • ξ)) (smul_ne_zero ht.ne' hξ)
  rw [fderiv_comp _ hd L.differentiableAt, L.fderiv, fderiv_const_smul hdiff] at key
  simpa [hL] using key

/-- Every directional derivative of a homogeneous symbol is smooth away from the zero
frequency. -/
theorem contDiffOn_fderiv_coefficient_apply (q : X × E) :
    ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ a.coefficient p q) {p | p.2 ≠ 0} :=
  (a.contDiffOn_coefficient.fderiv_of_isOpen (isOpen_compl_singleton.preimage continuous_snd)
    (by simp)).clm_apply contDiffOn_const

/-- The derivative of a homogeneous symbol in the spatial direction `v`; it is homogeneous of the
same degree. -/
noncomputable def spatialDeriv (v : X) : HomogeneousSymbol X E V W m :=
  mk' (fun p ↦ fderiv ℝ a.coefficient p (v, 0)) (a.contDiffOn_fderiv_coefficient_apply (v, 0))
    fun x ξ _ t ht ↦ by simpa using a.fderiv_coefficient_smul (x := x) (ξ := ξ) ht v 0

/-- The derivative of a homogeneous symbol of degree `m` in the frequency direction `w`; it is
homogeneous of degree `m - 1`. -/
noncomputable def frequencyDeriv (w : E) : HomogeneousSymbol X E V W (m - 1) :=
  mk' (fun p ↦ fderiv ℝ a.coefficient p (0, w)) (a.contDiffOn_fderiv_coefficient_apply (0, w))
    fun x ξ _ t ht ↦ by
      have h := a.fderiv_coefficient_smul (x := x) (ξ := ξ) ht 0 w
      have h0 : ((0 : X), t • w) = t • ((0 : X), w) := by simp
      rw [h0, ContinuousLinearMap.map_smul] at h
      simp [Real.rpow_sub_one ht.ne', div_eq_inv_mul, mul_smul, ← h, ht.ne']

/-- The spatial derivative is the derivative of the coefficient in the direction `(v, 0)`. At the
zero frequency both sides vanish, since the coefficient is zero along `ξ = 0`. -/
theorem coefficient_spatialDeriv_eq_fderiv (v : X) {x : X} {ξ : E} :
    (a.spatialDeriv v).coefficient (x, ξ) = fderiv ℝ a.coefficient (x, ξ) (v, 0) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · by_cases hd : DifferentiableAt ℝ a.coefficient (x, 0)
    · simpa using congrArg (fun L ↦ L v) (fderiv_slice_left hd)
    · simp [fderiv_zero_of_not_differentiableAt hd]
  · exact coefficient_mk'_of_ne_zero _ _ _ hξ

/-- At a nonzero frequency, the frequency derivative is the derivative of the coefficient in the
direction `(0, w)`. -/
theorem coefficient_frequencyDeriv_eq_fderiv (w : E) {x : X} {ξ : E} (hξ : ξ ≠ 0) :
    (a.frequencyDeriv w).coefficient (x, ξ) = fderiv ℝ a.coefficient (x, ξ) (0, w) :=
  coefficient_mk'_of_ne_zero _ _ _ hξ

/-- The spatial derivative is the partial derivative in the position. At the zero frequency both
sides vanish, since the coefficient is zero along `ξ = 0`. -/
@[simp]
theorem coefficient_spatialDeriv (v : X) {x : X} {ξ : E} :
    (a.spatialDeriv v).coefficient (x, ξ) = fderiv ℝ (fun y ↦ a.coefficient (y, ξ)) x v := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  rw [coefficient_spatialDeriv_eq_fderiv _ _,
    fderiv_slice_left (a.differentiableAt_coefficient (p := (x, ξ)) hξ)]
  rfl

/-- At a nonzero frequency, the frequency derivative is the partial derivative in the
frequency. -/
@[simp]
theorem coefficient_frequencyDeriv (w : E) {x : X} {ξ : E} (hξ : ξ ≠ 0) :
    (a.frequencyDeriv w).coefficient (x, ξ) = fderiv ℝ (fun η ↦ a.coefficient (x, η)) ξ w := by
  have h : HasFDerivAt (fun η ↦ a.coefficient (x, η))
      ((fderiv ℝ a.coefficient (x, ξ)).comp (ContinuousLinearMap.inr ℝ X E)) ξ :=
    (a.differentiableAt_coefficient (p := (x, ξ)) hξ).hasFDerivAt.comp ξ
      (hasFDerivAt_prodMk_right x ξ)
  rw [coefficient_frequencyDeriv_eq_fderiv _ _ hξ, h.fderiv]
  simp

/-! The spatial and frequency derivatives are linear in the symbol and in the direction. -/

/-! The derivatives commute with transport along an equality of degrees. -/

@[simp]
theorem spatialDeriv_castDegree (h : m = m') (v : X) :
    (a.castDegree h).spatialDeriv v = (a.spatialDeriv v).castDegree h := by
  subst h; simp

end Deriv

/-! ### Derivatives and images under coefficient maps -/

section MapDeriv

variable {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W']
  [NormedSpace ℂ W'] (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : HomogeneousSymbol X E V W m)

end MapDeriv

/-! ### The product rule for composition -/

section CompDeriv

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  (b : HomogeneousSymbol X E W U m') (a : HomogeneousSymbol X E V W m)

end CompDeriv

end HomogeneousSymbol

end TauCeti
