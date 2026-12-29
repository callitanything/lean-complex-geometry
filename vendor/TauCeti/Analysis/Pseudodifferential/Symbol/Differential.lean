/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Symbol/Differential.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.BesselPotentialSpace
public import TauCeti.Analysis.Pseudodifferential.DifferentialSymbol
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Elliptic
public import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates
import TauCeti.Algebra.Order.Antidiag.Pi
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds

/-!
# Differential operators as classical pseudodifferential operators

A differential operator `P u = ∑ i ∈ s, bᵢ(x) (∂^{vᵢ} u)(x)` on `ℝⁿ` with smooth coefficients
`bᵢ : ℝⁿ → (V →L[ℂ] W)` has the polynomial left Fourier symbol
`TauCeti.differentialSymbol s v b (x, ξ) = ∑ i ∈ s, (∏ j, i ⟪ξ, vᵢⱼ⟫) • bᵢ(x)`. This file shows
that this symbol is a classical symbol of order `m` as soon as every summand has order at most
`m`, so that differential operators belong to the classical calculus: ellipticity, the
composition expansion and the parametrix construction apply to them. The construction
`ofDifferentialSymbol` claims only the local symbol estimates and needs no bound on the
coefficients uniform in the position; coefficients bounded with all their derivatives give
estimates uniform in the position, and if in addition the top-order part has an inverse at unit
frequencies bounded uniformly in the position, the symbol is uniformly elliptic, as stated below.

The summands have homogeneous degrees, so each is a classical symbol with a single homogeneous
term (`TauCeti.ClassicalSymbol.ofContDiffHomogeneous`), and the operator is their sum after the
integer-step order inclusions.

The quantization of classical symbols is additive and homogeneous in the symbol
(`TauCeti.ClassicalSymbol.quantizeSchwartzValue_toSymbol_add` and
`TauCeti.ClassicalSymbol.quantizeSchwartzValue_toSymbol_smul`).

For the differential symbol of order `m`:

* `TauCeti.ClassicalSymbol.ofDifferentialSymbol`: the classical symbol of order `m`, with full
  symbol `differentialSymbol s v b`
  (`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol`);
* `TauCeti.ClassicalSymbol.quantizeSchwartzValue_ofDifferentialSymbol`: its quantization is the
  differential operator itself on Schwartz input, with no smoothing remainder;
* `TauCeti.ClassicalSymbol.mixedDeriv_nil_coefficient_toSymbol_ofDifferentialSymbol_eq_zero`:
  its full symbol is a polynomial of degree at most `m` in the frequency, whose frequency
  derivatives of every order above `m` vanish (`TauCeti.mixedDeriv_nil_differentialSymbol_eq_zero`),
  so that its composition expansion terminates;
* `TauCeti.ClassicalSymbol.coefficient_term_ofDifferentialSymbol`: its homogeneous term of degree
  `m - j` is the part of the symbol made of the summands of order `m - j`; in particular the
  principal symbol (`TauCeti.ClassicalSymbol.coefficient_principal_ofDifferentialSymbol`) is the
  sum of the top-order summands, in the angular-frequency convention `σ(∂_v) = i ⟪ξ, v⟫`;
* `TauCeti.ClassicalSymbol.isElliptic_ofDifferentialSymbol_iff`: the operator is elliptic exactly
  when the symbol of its top-order summands is invertible at every nonzero frequency; for scalar
  coefficients, `TauCeti.isInvertible_differentialSymbol_filter_smul_id` reduces this to the
  nonvanishing of the geometric top-order symbol `∑ bᵢ ∏ⱼ ⟪ξ, vᵢⱼ⟫`;
* `TauCeti.ClassicalSymbol.hasCompactSpatialSupport_toSymbol_ofDifferentialSymbol`: compactly
  supported coefficients give a symbol with compact spatial support;
* `TauCeti.ClassicalSymbol.isUniform_toSymbol_ofDifferentialSymbol`: coefficients whose derivatives
  of every order are bounded give a symbol whose estimates hold uniformly in the position, so the
  operator belongs to the uniform calculus on all of `ℝⁿ`; its action on `H^{r,p}` is identified in
  `TauCeti.Analysis.Pseudodifferential.Lp.Differential`;
* `TauCeti.ClassicalSymbol.exists_isUniformlyEllipticAbove_toSymbol_ofDifferentialSymbol`: if the
  top-order part is invertible at unit frequencies with an inverse bounded uniformly in the
  position, and the lower-order coefficients are bounded, the symbol is uniformly elliptic above
  some radius;
* `TauCeti.ClassicalSymbol.toDistr_quantizeSobolev_ofDifferentialSymbol`: for scalar coefficients
  of temperate growth whose symbol has compact spatial support, the extension of the quantization
  to the Bessel-potential space `H^r` is the differential operator acting on tempered
  distributions;
* `toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul` in the namespace
  `TauCeti.ClassicalSymbol`: its `H^{r,p}` counterpart for `1 < p < ∞` and coefficients
  `βᵢ(x) Aᵢ` with smooth compactly supported scalar `βᵢ` and constant matrices `Aᵢ`, and
  `toDistr_quantizeUniformBesselPotentialSpace_ofDifferentialSymbol_smul_id` for scalar
  coefficients;
* `TauCeti.ClassicalSymbol.ofDifferentialOperator`: the classical symbol of a differential
  operator `D` of order at most `m` on the smooth real functions on `ℝⁿ` in Grothendieck's sense
  (`TauCeti.differentialOperators`, defined by iterated commutators with multiplication operators,
  with no continuity assumed), through its coordinate expression `D = ∑_{|α| ≤ m} c_α ∂^α`
  (`Module.Basis.eq_coordinateOperator_coordinateCoeff`), as the symbol `ofDifferentialSymbol` of
  that coordinate expression, with indices `TauCeti.ClassicalSymbol.coordinateIndices`, derivative
  directions `TauCeti.ClassicalSymbol.coordinateWord` and coefficient maps
  `TauCeti.ClassicalSymbol.coordinateCoeffMap`
  (`TauCeti.ClassicalSymbol.ofDifferentialOperator_eq_ofDifferentialSymbol`), so its full symbol,
  its quantization on Schwartz input and its principal symbol are those of the coordinate
  expression
  (`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperator_eq_differentialSymbol`,
  `TauCeti.ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperator_eq_sum`,
  `TauCeti.ClassicalSymbol.coefficient_principal_ofDifferentialOperator_eq_differentialSymbol`).
  Its full symbol is
  `∑_{|α| ≤ m} c_α(x) (i ξ)^α`
  (`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperator`), and on Schwartz input
  its quantization is `D` itself, acting on `V`-valued functions componentwise
  (`TauCeti.ClassicalSymbol.map_quantizeSchwartzValue_ofDifferentialOperator`) and on
  complex-valued functions through their real and imaginary parts
  (`TauCeti.ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperator`). Its principal symbol is
  `i ^ m` times the geometric principal symbol `TauCeti.smoothPrincipalSymbol` of `D` at the
  covector `⟪ξ, ·⟫` (`TauCeti.ClassicalSymbol.coefficient_principal_ofDifferentialOperator`), so
  the two notions of ellipticity agree
  (`TauCeti.ClassicalSymbol.isElliptic_ofDifferentialOperator_iff`). The symbol vanishes at every
  position at which all outputs of `D` vanish
  (`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperator_eq_zero`), so it has
  compact spatial support when the outputs of `D` vanish outside a compact set
  (`TauCeti.ClassicalSymbol.hasCompactSpatialSupport_toSymbol_ofDifferentialOperator`);
* `TauCeti.ClassicalSymbol.ofDifferentialOperatorMatrix`: the classical symbol, with values in the
  `κ × ι` complex matrices, of a matrix `D` of such differential operators acting on `ℂ^ι`-valued
  functions, whose `(i, j)` entry is the symbol of `D i j`
  (`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperatorMatrix`). On Schwartz input
  its quantization is `u ↦ (∑ⱼ D i j uⱼ)ᵢ`
  (`TauCeti.ClassicalSymbol.map_quantizeSchwartzValue_ofDifferentialOperatorMatrix`), and the
  entries of its principal symbol are `i ^ m` times the geometric principal symbols of the entries
  of `D` (`TauCeti.ClassicalSymbol.coefficient_principal_ofDifferentialOperatorMatrix`). This is the
  form a differential operator between vector bundles takes in a chart and in frames. Its full
  symbol, its quantization and its principal symbol are those of the coordinate expression
  `∑_{|α| ≤ m} c_α ∂^α` with the matrices `TauCeti.ClassicalSymbol.coordinateCoeffMatrix` of
  coordinate coefficients of the entries
  (`coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_differentialSymbol`,
  `quantizeSchwartzValue_ofDifferentialOperatorMatrix_eq_sum` and
  `coefficient_principal_ofDifferentialOperatorMatrix_eq_differentialSymbol` in the namespace
  `TauCeti.ClassicalSymbol`);
* `TauCeti.ClassicalSymbol.negLaplacian`: the classical symbol of the negative Laplacian
  `-∑ⱼ ∂ⱼ²`, with full symbol `‖ξ‖²` (`TauCeti.ClassicalSymbol.coefficient_toSymbol_negLaplacian`)
  and principal symbol `HomogeneousSymbol.normRpow _ _ V 2`
  (`TauCeti.ClassicalSymbol.principal_negLaplacian`) and no further homogeneous terms
  (`TauCeti.ClassicalSymbol.term_negLaplacian_succ`); it is elliptic
  (`TauCeti.ClassicalSymbol.isElliptic_negLaplacian`), and its quantization is Mathlib's `-Δ` on
  Schwartz input (`TauCeti.ClassicalSymbol.quantizeSchwartzValue_negLaplacian`);
* `TauCeti.ClassicalSymbol.ofLinear`: the classical symbol of order `1` of a first-order operator
  `u ↦ -i ∑ⱼ L(eⱼ) ∂ⱼ u` with constant coefficients, given by a real-linear `L` of the frequency,
  with full and principal symbol `L ξ` (`TauCeti.ClassicalSymbol.principal_ofLinear`) and no
  further homogeneous terms (`TauCeti.ClassicalSymbol.term_ofLinear_succ`), so that its
  remainder after `N ≥ 1` terms is `(1 - χ(ξ)) L ξ`
  (`TauCeti.ClassicalSymbol.coefficient_remainder_ofLinear`); its
  quantization is this operator on Schwartz input
  (`TauCeti.ClassicalSymbol.quantizeSchwartzValue_ofLinear`), and it is elliptic exactly when `L ξ`
  is invertible at every nonzero frequency (`TauCeti.ClassicalSymbol.isElliptic_ofLinear_iff`).

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (1.1)–(1.4) and (1.17).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open scoped ContDiff RealInnerProductSpace LineDeriv SchwartzMap

namespace TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

open HomogeneousSymbol

/-! ### Differential operators -/

namespace ClassicalSymbol

/-- The quantization of a sum of classical symbols is the sum of their quantizations. -/
theorem quantizeSchwartzValue_toSymbol_add (a b : ClassicalSymbol n V W m)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (a + b).toSymbol.coefficient u x =
      quantizeSchwartzValue a.toSymbol.coefficient u x +
        quantizeSchwartzValue b.toSymbol.coefficient u x := by
  rw [toSymbol_add, Symbol.coefficient_add, Symbol.quantizeSchwartzValue_coefficient_add]

/-- The quantization of a scalar multiple of a classical symbol is the scalar multiple of its
quantization. -/
theorem quantizeSchwartzValue_toSymbol_smul (c : ℂ) (a : ClassicalSymbol n V W m)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (c • a).toSymbol.coefficient u x =
      c • quantizeSchwartzValue a.toSymbol.coefficient u x := by
  rw [toSymbol_smul, Symbol.coefficient_smul, quantizeSchwartzValue_smul_left]

variable {ι : Type*} {k : ι → ℕ}

/-- The classical symbol of order `m` of the differential operator
`u ↦ ∑ i ∈ s, bᵢ(x) (∂^{vᵢ} u)(x)` with smooth coefficients `bᵢ`, where the summand `i` has order
`k i ≤ m`. Its full symbol is the polynomial `TauCeti.differentialSymbol s v b`
(`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol`), and its homogeneous term of
degree `m - j` collects the summands of order `m - j`
(`TauCeti.ClassicalSymbol.coefficient_term_ofDifferentialSymbol`). -/
def ofDifferentialSymbol (m : ℕ) (s : Finset ι) (v : ∀ i, Fin (k i) → CoordinateSpace n)
    (b : ι → CoordinateSpace n → V →L[ℂ] W) (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i))
    (hk : ∀ i ∈ s, k i ≤ m) : ClassicalSymbol n V W m :=
  ∑ i ∈ s.attach, inclusion (m - k i) (by rw [Nat.cast_sub (hk i i.property)]; ring)
    (ofContDiffHomogeneous (m := k i) (differentialSymbol {i.val} v b)
      (contDiff_differentialSymbol _ v fun j hj ↦ Finset.mem_singleton.1 hj ▸ hb i i.property)
      fun x ξ _ t _ ↦ by
        rw [Real.rpow_natCast]
        exact differentialSymbol_smul_snd _ v b (fun j hj ↦ by rw [Finset.mem_singleton.1 hj])
          x ξ t)

variable (m : ℕ) (s : Finset ι) (v : ∀ i, Fin (k i) → CoordinateSpace n)
  (b : ι → CoordinateSpace n → V →L[ℂ] W) (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i))
  (hk : ∀ i ∈ s, k i ≤ m)

/-- The full symbol of `ClassicalSymbol.ofDifferentialSymbol` is the polynomial differential
symbol. -/
@[simp]
theorem coefficient_toSymbol_ofDifferentialSymbol :
    (ofDifferentialSymbol m s v b hb hk).toSymbol.coefficient = differentialSymbol s v b := by
  funext p
  simp only [ofDifferentialSymbol, toSymbol_sum, Symbol.coefficient_sum, Finset.sum_apply,
    toSymbol_inclusion,
    Symbol.coefficient_inclusion, toSymbol_ofContDiffHomogeneous,
    Symbol.coefficient_ofContDiffHomogeneous]
  rw [Finset.sum_attach s fun i ↦ differentialSymbol {i} v b p, differentialSymbol_def]
  exact Finset.sum_congr rfl fun i _ ↦ differentialSymbol_singleton i v b p

/-- **Differential operators are pseudodifferential operators.** On Schwartz input, the
quantization of the classical symbol of a differential operator is the differential operator,
with no smoothing remainder. -/
theorem quantizeSchwartzValue_ofDifferentialSymbol [CompleteSpace V] [CompleteSpace W]
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (ofDifferentialSymbol m s v b hb hk).toSymbol.coefficient u x =
      ∑ i ∈ s, b i x (∂^{v i} u x) := by
  rw [coefficient_toSymbol_ofDifferentialSymbol, quantizeSchwartzValue_differentialSymbol]

/-- The homogeneous term of degree `m - j` of the classical symbol of a differential operator is,
away from `ξ = 0`, the differential symbol of its summands of order `m - j`. -/
theorem coefficient_term_ofDifferentialSymbol (j : ℕ) {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    ((ofDifferentialSymbol m s v b hb hk).term j).coefficient (x, ξ) =
      differentialSymbol {i ∈ s | k i + j = m} v b (x, ξ) := by
  simp only [ofDifferentialSymbol, term_sum, coefficient_sum, Finset.sum_apply]
  rw [differentialSymbol_def, Finset.sum_filter, ← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hki := hk i i.property
  rw [term_inclusion]
  split_ifs with hj hkj hkj
  · -- The summand `i` has order `m - j`: its term of degree `m - j` is its principal symbol.
    rw [coefficient_castDegree, coefficient_congr_index (ofContDiffHomogeneous _ _ _).term
      (show j - (m - k i) = 0 by omega), ← coefficient_principal, principal_ofContDiffHomogeneous,
      coefficient_mk'_of_ne_zero _ _ _ hξ, differentialSymbol_singleton]
  · -- Otherwise the summand only contributes to the terms of other degrees.
    obtain ⟨l, hl⟩ : ∃ l, j - (m - k i) = l + 1 := ⟨j - (m - k i) - 1, by omega⟩
    rw [coefficient_castDegree, coefficient_congr_index (ofContDiffHomogeneous _ _ _).term hl,
      term_ofContDiffHomogeneous_succ, coefficient_zero, Pi.zero_apply]
  · omega
  · rw [coefficient_zero, Pi.zero_apply]

/-- The principal symbol of the classical symbol of a differential operator of order `m` is,
away from `ξ = 0`, the differential symbol of its summands of order exactly `m`. In particular
`σ(∂_v)(ξ) = i ⟪ξ, v⟫`. -/
theorem coefficient_principal_ofDifferentialSymbol {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (ofDifferentialSymbol m s v b hb hk).principal.coefficient (x, ξ) =
      differentialSymbol {i ∈ s | k i = m} v b (x, ξ) := by
  rw [coefficient_principal, coefficient_term_ofDifferentialSymbol m s v b hb hk 0 hξ]
  simp

section Sobolev

open MeasureTheory
open scoped BesselPotentialSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

end Sobolev

section BesselPotentialSpace

open LineDeriv
open scoped BesselPotentialSpace ENNReal

variable [FiniteDimensional ℂ V] [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

end BesselPotentialSpace

/-! ### The Laplacian -/

/-! ### First-order operators with constant coefficients -/

end ClassicalSymbol

/-! ### Differential operators in Grothendieck's sense -/

namespace ClassicalSymbol

open Finset
open scoped _root_.Manifold

/-- The standard basis of `ℝⁿ`, along which differential operators are written in coordinates. -/
private abbrev coordinateBasis (n : ℕ) : Module.Basis (Fin n) ℝ (CoordinateSpace n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

private theorem coordinateBasis_apply (i : Fin n) :
    coordinateBasis n i = EuclideanSpace.single i 1 := by
  simp [EuclideanSpace.basisFun_apply]

variable (n) in
/-- The multi-indices `α : Fin n → ℕ` of total degree `∑ i, α i ≤ m`, which index the coordinate
expression `∑_{|α| ≤ m} c_α ∂^α` of a differential operator of order at most `m` on `ℝⁿ`. -/
def coordinateIndices (m : ℕ) : Finset (Fin n → ℕ) :=
  (range (m + 1)).biUnion (piAntidiag univ)

/-- The multi-indices of the coordinate expression of an operator of order at most `m` are those
of total degree at most `m`. -/
@[simp]
theorem mem_coordinateIndices {m : ℕ} {α : Fin n → ℕ} :
    α ∈ coordinateIndices n m ↔ ∑ i, α i ≤ m :=
  ⟨sum_le_of_mem_biUnion_piAntidiag, fun h ↦ mem_biUnion.2
    ⟨_, mem_range.2 (Nat.lt_succ_iff.2 h), mem_piAntidiag.2 ⟨rfl, by simp⟩⟩⟩

/-- The directions of the derivative `∂^α` in the coordinate expression of a differential
operator: the `i`-th vector of the standard basis of `ℝⁿ`, listed `α i` times
(`multiIndexWord`). -/
def coordinateWord (α : Fin n → ℕ) (j : Fin (∑ i, α i)) : CoordinateSpace n :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (multiIndexWord α j)

/-- `coordinateWord α j` is the standard basis vector of `ℝⁿ` in the direction
`multiIndexWord α j`. -/
@[simp]
theorem coordinateWord_apply (α : Fin n → ℕ) (j : Fin (∑ i, α i)) :
    coordinateWord α j = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (multiIndexWord α j) :=
  (rfl)

variable (V) in
/-- The coefficient maps `c_α(x) • id` on `V` of the coordinate expression `∑_{|α| ≤ m} c_α ∂^α`
of a differential operator `D` on the smooth real functions on `ℝⁿ`, where
`c_α = coordinateCoeff` are the coordinate coefficients of `D`. -/
def coordinateCoeffMap {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m)
    (α : Fin n → ℕ) (x : CoordinateSpace n) : V →L[ℂ] V :=
  (coordinateCoeff (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.smoothCoord D.val α x : ℂ) •
    ContinuousLinearMap.id ℂ V

/-- The coefficient map `coordinateCoeffMap V D α x` is `c_α(x) • id` for the coordinate coefficient
`c_α = coordinateCoeff` of `D`. -/
@[simp]
theorem coordinateCoeffMap_apply {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m)
    (α : Fin n → ℕ) (x : CoordinateSpace n) :
    coordinateCoeffMap V D α x =
      (coordinateCoeff (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.smoothCoord D.val α x : ℂ) •
        ContinuousLinearMap.id ℂ V :=
  (rfl)

variable (V) in
/-- The coefficient maps of the coordinate expression of a differential operator are smooth. -/
theorem contDiff_coordinateCoeffMap {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m)
    (α : Fin n → ℕ) : ContDiff ℝ ∞ (coordinateCoeffMap V D α) :=
  (Complex.ofRealCLM.contDiff.comp (coordinateCoeff _ D.val α).contMDiff.contDiff).smul
    contDiff_const

variable (V) in
/-- The classical symbol of order `m` of a differential operator `D` of order at most `m` on the
smooth real functions on `ℝⁿ`, in Grothendieck's sense of iterated commutators with multiplication
operators, acting on `V`-valued functions componentwise. Writing `D = ∑_{|α| ≤ m} c_α ∂^α` in the
coordinates of `ℝⁿ` (`Module.Basis.eq_coordinateOperator_coordinateCoeff`), it is the polynomial
symbol `∑_{|α| ≤ m} c_α(x) (i ξ)^α`
(`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperator`), whose quantization on
Schwartz input is `D`
(`TauCeti.ClassicalSymbol.map_quantizeSchwartzValue_ofDifferentialOperator`). Only the local
symbol estimates hold: the coefficients need not be bounded. -/
def ofDifferentialOperator {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m) :
    ClassicalSymbol n V V m :=
  ofDifferentialSymbol (k := fun α ↦ ∑ i, α i) m (coordinateIndices n m) coordinateWord
    (coordinateCoeffMap V D) (fun α _ ↦ contDiff_coordinateCoeffMap V D α)
    fun α hα ↦ (mem_coordinateIndices (α := α)).1 hα

variable {m : ℕ}
  (D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m)

variable (V) in
/-- **The coordinate expression of a differential operator.** `ofDifferentialOperator V D` is the
classical symbol `TauCeti.ClassicalSymbol.ofDifferentialSymbol` of the differential operator
`∑_{|α| ≤ m} c_α ∂^α` (summed over `coordinateIndices`), with coefficient maps `c_α • id`
(`coordinateCoeffMap`) from the coordinate coefficients `c_α = coordinateCoeff` of `D`, where
`∂^α` differentiates `α i` times along the `i`-th vector of the standard basis of `ℝⁿ`
(`coordinateWord`). So the results on differential symbols, such as the parametrices of operators
of Laplace type, apply to the symbol of `D`. -/
theorem ofDifferentialOperator_eq_ofDifferentialSymbol :
    ofDifferentialOperator V D = ofDifferentialSymbol (k := fun α ↦ ∑ i, α i) m
      (coordinateIndices n m) coordinateWord (coordinateCoeffMap V D)
      (fun α _ ↦ contDiff_coordinateCoeffMap V D α)
      fun α hα ↦ (mem_coordinateIndices (α := α)).1 hα :=
  (rfl)

/-- On Schwartz input `u`, the quantization of `ofDifferentialOperator V D` is the coordinate
expression `∑_{|α| ≤ m} c_α ∂^α u` of `D`. -/
theorem quantizeSchwartzValue_ofDifferentialOperator_eq_sum [CompleteSpace V]
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (ofDifferentialOperator V D).toSymbol.coefficient u x =
      ∑ α ∈ coordinateIndices n m, coordinateCoeffMap V D α x (∂^{coordinateWord α} u x) := by
  rw [ofDifferentialOperator_eq_ofDifferentialSymbol, quantizeSchwartzValue_ofDifferentialSymbol]

/-- Away from `ξ = 0`, the principal symbol of `ofDifferentialOperator V D` is the differential
symbol of the summands of order exactly `m` of the coordinate expression of `D`. -/
theorem coefficient_principal_ofDifferentialOperator_eq_differentialSymbol
    {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (ofDifferentialOperator V D).principal.coefficient (x, ξ) =
      differentialSymbol {α ∈ coordinateIndices n m | ∑ i, α i = m} coordinateWord
        (coordinateCoeffMap V D) (x, ξ) := by
  rw [ofDifferentialOperator_eq_ofDifferentialSymbol,
    coefficient_principal_ofDifferentialSymbol _ _ _ _ _ _ hξ]

/-- The differential symbol of the coordinate expression `∑_{α ∈ t} c_α ∂^α` of `D` is
`∑_{α ∈ t} c_α(x) (i ξ)^α`. -/
private theorem differentialSymbol_coordinateCoeffMap (t : Finset (Fin n → ℕ))
    (x ξ : CoordinateSpace n) :
    differentialSymbol t coordinateWord (coordinateCoeffMap V D) (x, ξ) =
      ∑ α ∈ t, ((coordinateCoeff (coordinateBasis n).smoothCoord D.val α x : ℂ) *
        ∏ i, (Complex.I * ξ i) ^ α i) • ContinuousLinearMap.id ℂ V := by
  rw [differentialSymbol_def]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [coordinateCoeffMap_apply, smul_smul]
  simp only [coordinateWord_apply]
  rw [prod_multiIndexWord α fun i ↦ Complex.I * (⟪ξ, coordinateBasis n i⟫ : ℂ), mul_comm]
  simp [coordinateBasis_apply, EuclideanSpace.inner_single_right]

/-- **Differential operators are pseudodifferential operators.** On Schwartz input `u`, the
quantization of `ofDifferentialOperator V D` is the differential operator `D` acting on `V`-valued
functions componentwise: for every real-linear functional `ℓ` on `V`, its image under `ℓ` is `D`
applied to the smooth function `ℓ ∘ u`. -/
theorem map_quantizeSchwartzValue_ofDifferentialOperator [CompleteSpace V] (ℓ : V →L[ℝ] ℝ)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    ℓ (quantizeSchwartzValue (ofDifferentialOperator V D).toSymbol.coefficient u x) =
      D.val ⟨fun y ↦ ℓ (u y), (ℓ.contDiff.comp (u.smooth ⊤)).contMDiff⟩ x := by
  set g : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ :=
    ⟨fun y ↦ ℓ (u y), (ℓ.contDiff.comp (u.smooth ⊤)).contMDiff⟩
  rw [congr($((coordinateBasis n).eq_coordinateOperator_coordinateCoeff D.property) g x),
    quantizeSchwartzValue_ofDifferentialOperator_eq_sum, coordinateIndices,
    sum_biUnion_piAntidiag]
  simp only [coordinateOperator_apply, ContMDiffMap.coe_sum, Finset.sum_apply, map_sum]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun α _ ↦ ?_
  -- `ℓ` commutes with the derivative `∂^α`, taken along the word listing each coordinate `i`
  -- exactly `αᵢ` times.
  have hu := ℓ.iteratedFDeriv_comp_left (u.smooth ⊤).contDiffAt (x := x)
    (i := ∑ i, α i) (by exact_mod_cast le_top)
  have hu' : ℓ (iteratedFDeriv ℝ (∑ i, α i) u x (coordinateWord α)) =
      iteratedFDeriv ℝ (∑ i, α i) g x (coordinateWord α) := by
    rw [ContMDiffMap.coeFn_mk]
    exact congr($hu _).symm
  simp only [coordinateCoeffMap_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    Complex.coe_smul, map_smul, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, hu',
    smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply,
    multiIndexDeriv_apply_eq_iteratedFDeriv_multiIndexWord, Function.comp_def]
  exact mul_comm _ _

/-- **The principal symbol of a differential operator.** Away from `ξ = 0`, the principal symbol
of `ofDifferentialOperator V D` is `i ^ m` times the geometric principal symbol of `D`, defined by
iterated commutators (`TauCeti.smoothPrincipalSymbol`), at the covector `⟪ξ, ·⟫`. This is the
angular-frequency convention `σ(∂ⱼ) = i ξⱼ`. -/
theorem coefficient_principal_ofDifferentialOperator {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (ofDifferentialOperator V D).principal.coefficient (x, ξ) =
      (Complex.I ^ m * smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := x)
        BoundarylessManifold.isInteriorPoint D (innerSL ℝ ξ) : ℂ) • ContinuousLinearMap.id ℂ V := by
  -- The covector `⟪ξ, ·⟫` as a cotangent vector at `x`.
  obtain ⟨η, hη⟩ : ∃ η : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, η = innerSL ℝ ξ :=
    ⟨_, rfl⟩
  have hinner (i : Fin n) : η (coordinateBasis n i) = ξ i := by
    rw [hη, coordinateBasis_apply]
    exact (EuclideanSpace.inner_single_right i (1 : ℝ) ξ).trans (by simp)
  have hσ := (coordinateBasis n).smoothPrincipalSymbol_eq_sum_coordinateCoeff D x η
  simp only [hinner] at hσ
  rw [← hη, coefficient_principal_ofDifferentialOperator_eq_differentialSymbol D hξ,
    differentialSymbol_coordinateCoeffMap, hσ, Complex.ofReal_sum, mul_sum, sum_smul]
  refine sum_congr ?_ fun α hα ↦ ?_
  · ext α
    simp only [mem_filter, mem_coordinateIndices, mem_piAntidiag, mem_univ, ne_eq, implies_true,
      and_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
  · have hαm : ∑ i, α i = m := (mem_piAntidiag.1 hα).1
    congr 1
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, hαm, Complex.ofReal_mul,
      Complex.ofReal_prod, Complex.ofReal_pow]
    ring

/-! ### Matrices of differential operators -/

section Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ}
  (D : κ → ι → differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m)

end Matrix

end ClassicalSymbol

end TauCeti
