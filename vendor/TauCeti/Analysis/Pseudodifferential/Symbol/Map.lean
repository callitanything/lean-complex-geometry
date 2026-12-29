/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Symbol/Map.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Smoothing

/-!
# Images of symbols under maps of the coefficient spaces

The image of a symbol under a continuous linear map of the coefficient spaces, such as conjugation
by isomorphisms of `V` and `W`, or the passage `ℓ ∘ a ∘ e` to a scalar entry
(`TauCeti.Symbol.entryMap`) and back (`TauCeti.Symbol.singleEntryMap`), has the same order
(`TauCeti.Symbol.map`), vanishes wherever the symbol does
(`TauCeti.Symbol.coefficient_map_eq_zero_of_coefficient_eq_zero`), and commutes with raising the
order (`TauCeti.Symbol.map_inclusion`) and with mixed, spatial and frequency derivatives
(`TauCeti.Symbol.mixedDeriv_map`, `TauCeti.Symbol.spatialDeriv_map`,
`TauCeti.Symbol.frequencyDeriv_map`). In particular, if every value of a symbol commutes with an
operator `T`, so do the values of its derivatives
(`TauCeti.Symbol.commute_coefficient_spatialDeriv`,
`TauCeti.Symbol.commute_coefficient_frequencyDeriv`). The entry map is the restriction of scalars
of a complex-linear map (`TauCeti.Symbol.entryMapL`,
`TauCeti.Symbol.entryMap_eq_restrictScalars`). The scalar entry `ℓ ∘ T ∘ e` of an operator
`T` has norm at most `‖ℓ‖ ‖e‖ ‖T‖` (`TauCeti.Symbol.norm_entryMap_apply_le`). The entries along a
basis of a matrix symbol conjugated by the coordinates in that basis are its matrix entries
(`TauCeti.Symbol.map_arrowCongr_map_entryMap_basis`).

The image of a symbol with estimates uniform in the position, or with compact spatial support, has
the same property (`TauCeti.Symbol.IsUniform.map`, `TauCeti.Symbol.HasCompactSpatialSupport.map`),
as does the image of a smoothing symbol (`TauCeti.Symbol.IsSmoothing.map`).

The product `ψ(x) a(x, ξ)` of a symbol with a smooth function of the position
(`TauCeti.Symbol.smulLeft`, with coefficient `TauCeti.Symbol.coefficient_smulLeft`, and
`TauCeti.Symbol.coefficient_smulLeft_ofReal` for a real `ψ`) is a symbol of the same order, with
compact spatial support when `a` or `ψ` has compact support
(`TauCeti.Symbol.HasCompactSpatialSupport.smulLeft`,
`TauCeti.Symbol.hasCompactSpatialSupport_smulLeft`), and smoothing when `a` is smoothing
(`TauCeti.Symbol.IsSmoothing.smulLeft`).
-/

public section

noncomputable section

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

section Map

variable {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W']
  [NormedSpace ℂ W']

/-- The image `x, ξ ↦ Φ (a(x, ξ))` of a symbol under a continuous linear map `Φ` of the coefficient
spaces is a symbol of the same order. For isomorphisms `e₁ : V ≃L[ℂ] V'` and `e₂ : W ≃L[ℂ] W'`,
conjugation `T ↦ e₂ ∘ T ∘ e₁⁻¹` transports symbols with coefficients in `V →L[ℂ] W` to symbols
with coefficients in `V' →L[ℂ] W'`. -/
def map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : Symbol n V W m) : Symbol n V' W' m where
  coefficient := Φ ∘ a.coefficient
  contDiff_coefficient := Φ.contDiff.comp a.contDiff_coefficient
  exists_bound K hK α β := by
    obtain ⟨C, hC0, hC⟩ := a.exists_bound K hK α β
    refine ⟨‖Φ‖ * C, by positivity, fun x hx ξ ↦ ?_⟩
    rw [Φ.mixedDeriv_comp_left a.contDiff_coefficient, mul_assoc]
    exact Φ.le_opNorm_of_le (hC x hx ξ)

@[simp]
theorem coefficient_map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) : (a.map Φ).coefficient p = Φ (a.coefficient p) :=
  (rfl)

/-- The image under a continuous linear map of a difference of symbols is the difference of the
images. -/
@[simp]
protected theorem map_sub (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a b : Symbol n V W m) :
    (a - b).map Φ = a.map Φ - b.map Φ := by
  ext1
  funext p
  simp

/-- The image under a continuous linear map of a symbol vanishes wherever the symbol does. -/
theorem coefficient_map_eq_zero_of_coefficient_eq_zero (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W'))
    {a : Symbol n V W m} {p : CoordinateSpace n × CoordinateSpace n} (ha : a.coefficient p = 0) :
    (a.map Φ).coefficient p = 0 := by
  rw [coefficient_map, ha, map_zero]

/-- Mixed derivatives commute with the image under a continuous linear map. -/
@[simp]
theorem mixedDeriv_map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : Symbol n V W m)
    (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (a.map Φ).coefficient x ξ = Φ (mixedDeriv α β a.coefficient x ξ) :=
  Φ.mixedDeriv_comp_left a.contDiff_coefficient α β x ξ

/-- If `Φ` acts on the coefficients by `T ↦ L ∘ T ∘ K`, the coefficient of the image symbol is
`L ∘ a(x, ξ) ∘ K`. -/
theorem coefficient_map_eq_comp_comp {Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')} (L : W →L[ℂ] W')
    (K : V' →L[ℂ] V) (hΦ : ∀ T, Φ T = L ∘L T ∘L K) (a : Symbol n V W m) :
    (a.map Φ).coefficient = fun p ↦ L ∘L a.coefficient p ∘L K :=
  funext fun p ↦ by rw [coefficient_map, hΦ]

/-- The complex-linear map `T ↦ ℓ ∘ T ∘ e` of coefficients, sending an operator `V →L[ℂ] W` to
the scalar entry determined by a vector `e ∈ V` and a functional `ℓ` on `W`.
`TauCeti.Symbol.entryMap` is its restriction of scalars to `ℝ`, the form taken by
`TauCeti.Symbol.map`; lemmas stated for images under complex-linear maps apply to it through
`TauCeti.Symbol.entryMap_eq_restrictScalars`. -/
def entryMapL (ℓ : W →L[ℂ] ℂ) (e : V) : (V →L[ℂ] W) →L[ℂ] (ℂ →L[ℂ] ℂ) :=
  (ContinuousLinearMap.compL ℂ ℂ W ℂ ℓ).comp
    ((ContinuousLinearMap.compL ℂ ℂ V W).flip (ContinuousLinearMap.toSpanSingleton ℂ e))

/-- The map `T ↦ ℓ ∘ T ∘ e` of coefficients, sending an operator `V →L[ℂ] W` to the scalar entry
determined by a vector `e ∈ V` and a functional `ℓ` on `W`. The image `a.map (entryMap ℓ e)` of a
symbol is its scalar entry `ℓ ∘ a(x, ξ) ∘ e`, through which a matrix-valued quantization is
computed componentwise. -/
def entryMap (ℓ : W →L[ℂ] ℂ) (e : V) : (V →L[ℂ] W) →L[ℝ] (ℂ →L[ℂ] ℂ) :=
  (entryMapL ℓ e).restrictScalars ℝ

@[simp]
theorem entryMap_apply (ℓ : W →L[ℂ] ℂ) (e : V) (T : V →L[ℂ] W) :
    entryMap ℓ e T = ℓ ∘L T ∘L ContinuousLinearMap.toSpanSingleton ℂ e :=
  (rfl)

/-- The map `T ↦ w ∘ T ∘ K` of coefficients, placing a scalar entry `T : ℂ →L[ℂ] ℂ` into
`V →L[ℂ] W` along a functional `K` on `V` and a vector `w ∈ W`; in the opposite direction to
`TauCeti.Symbol.entryMap`. Summing the images `a.map (singleEntryMap K w)` of scalar symbols over
dual bases assembles a matrix-valued symbol from its entries. -/
def singleEntryMap (K : V →L[ℂ] ℂ) (w : W) : (ℂ →L[ℂ] ℂ) →L[ℝ] (V →L[ℂ] W) :=
  ((ContinuousLinearMap.compL ℂ V ℂ W (ContinuousLinearMap.toSpanSingleton ℂ w)).comp
    ((ContinuousLinearMap.compL ℂ V ℂ ℂ).flip K)).restrictScalars ℝ

@[simp]
theorem singleEntryMap_apply (K : V →L[ℂ] ℂ) (w : W) (T : ℂ →L[ℂ] ℂ) :
    singleEntryMap K w T = ContinuousLinearMap.toSpanSingleton ℂ w ∘L T ∘L K :=
  (rfl)

theorem HasCompactSpatialSupport.map {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) : (a.map Φ).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  exact hasCompactSpatialSupport_iff.2
    ⟨K, hK, fun x hx ξ ↦ coefficient_map_eq_zero_of_coefficient_eq_zero Φ (hKa x hx ξ)⟩

/-- The image of a symbol with estimates uniform in the position under a continuous linear map of
the coefficient spaces again has estimates uniform in the position. -/
theorem IsUniform.map {a : Symbol n V W m} (ha : a.IsUniform)
    (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) : (a.map Φ).IsUniform := by
  refine isUniform_iff.2 fun α β ↦ ?_
  obtain ⟨C, hC0, hC⟩ := isUniform_iff.1 ha α β
  refine ⟨‖Φ‖ * C, by positivity, fun x ξ ↦ ?_⟩
  rw [mixedDeriv_map, mul_assoc]
  exact Φ.le_opNorm_of_le (hC x ξ)

end Map

section SmulLeft

open scoped ContDiff

/-- The product `ψ(x) a(x, ξ)` of a symbol `a` with a smooth scalar function `ψ` of the position,
a symbol of the same order as `a`: the composition with the symbol of multiplication by `ψ`. -/
def smulLeft {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (a : Symbol n V W m) :
    Symbol n V W m :=
  inclusion (zero_add m).le
    ((ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ W) (hψ.smul contDiff_const)).comp a)

@[simp]
theorem coefficient_smulLeft {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (a : Symbol n V W m) (p : CoordinateSpace n × CoordinateSpace n) :
    (smulLeft hψ a).coefficient p = ψ p.1 • a.coefficient p := by
  simp [smulLeft, coefficient_inclusion, ContinuousLinearMap.smul_comp]

/-- Multiplying any symbol by a compactly supported smooth function of the position gives a symbol
with compact spatial support. -/
theorem hasCompactSpatialSupport_smulLeft {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (a : Symbol n V W m) :
    (smulLeft hψ a).HasCompactSpatialSupport :=
  hasCompactSpatialSupport_iff.2
    ⟨tsupport ψ, hψc, fun x hx ξ ↦ by simp [image_eq_zero_of_notMem_tsupport hx]⟩

end SmulLeft

end Symbol

end TauCeti
