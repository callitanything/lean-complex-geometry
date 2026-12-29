/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/InteriorRegularity.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.BesselPotentialSpace
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
public import TauCeti.Analysis.Distribution.TemperedDistribution.Conjugation
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Kernel
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Elliptic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Dyadic
public import TauCeti.Analysis.Pseudodifferential.TemperedDistribution
public import TauCeti.Analysis.Sobolev.BesselPotential.Besov
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Interior elliptic regularity on Bessel-potential and Besov spaces

Let `a` be a symbol of order `m` on `ℝⁿ` with a *formal left parametrix*: a symbol `b` of order
`-m` whose formal composition with `a` is the identity,

`1 ∼ ∑ₖ sharpTerm b a k`,

meaning that `1 - ∑_{k < N} sharpTerm b a k` is a symbol of order `-N` for every `N`. This is a
left parametrix of `Op(a)` on the level of symbols, and ellipticity of `a` is what makes it exist:
every symbol elliptic above some radius has one
(`TauCeti.Symbol.IsEllipticAbove.exists_isAsymptoticSum_sharpTerm`). These symbol-level results
are in `TauCeti.Analysis.Pseudodifferential.Composition.Parametrix`.

To apply `Op(a)` to distributions of finite Sobolev order, localize: let `ψ` be a compactly
supported Schwartz function and `p` a symbol of order `m` with compact spatial support which
agrees with `a` at all positions near the support of `ψ`, for instance `φ(x) a(x, ξ)` for a
cutoff `φ` equal to `1` near the support of `ψ`. This file proves the **interior regularity**
of `Op(a)`:

* `TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeSobolev`: if `u ∈ H^r` and
  `Op(p) u ∈ H^s`, then `ψ u ∈ H^{s + m}`. A distribution gains back near the support of `ψ` the
  `m` derivatives that `Op(a)` takes away.
* `TauCeti.Symbol.exists_norm_sobolev_le_of_toDistr_eq_smulLeftCLM`: the **interior estimate**
  `‖ψ u‖_{H^{s + m}} ≤ C (‖Op(p) u‖_{H^s} + ‖u‖_{H^r})` for `u ∈ H^r` with `Op(p) u ∈ H^s`, for
  all real `r` and `s`, with a constant `C` independent of `u`.

The same holds on the `Lᵖ` Bessel-potential spaces `H^{s,p}`, `1 < p < ∞`, for finite-dimensional
`V` and `W`, with the operators `TauCeti.Symbol.quantizeUniformBesselPotentialSpace` in place of
`TauCeti.Symbol.quantizeSobolev`; there the localized symbol is called `c`, since `p` is the
exponent:

* `TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace`: if
  `u ∈ H^{r,p}` and `Op(c) u ∈ H^{s,p}`, then `ψ u ∈ H^{s + m,p}`, and
  `IsEllipticAbove.memSobolev_smulLeftCLM_of_memSobolev_quantizeUniformBesselPotentialSpace` in
  the namespace `TauCeti.Symbol` for a symbol `a` elliptic above some radius.
* `TauCeti.Symbol.exists_norm_le_of_toDistr_eq_smulLeftCLM`: the interior estimate
  `‖ψ u‖_{H^{s + m,p}} ≤ C (‖Op(c) u‖_{H^{s,p}} + ‖u‖_{H^{r,p}})` for `u ∈ H^{r,p}` with
  `Op(c) u ∈ H^{s,p}`, for all real `r` and `s`, and
  `TauCeti.Symbol.IsEllipticAbove.exists_norm_le_of_toDistr_eq_smulLeftCLM` for a symbol `a`
  elliptic above some radius. It bounds every element of `H^{s + m,p}` with the tempered
  distribution `ψ u`.

For a scalar symbol `a`, the same argument runs once on all tempered distributions, with
`TauCeti.Symbol.quantizeTempered`:

* `TauCeti.Symbol.exists_smulLeftCLM_eq_quantizeTempered_sub_quantizeTempered`: the local
  parametrix identity `ψ u = Op(ψ b) (Op(c) u) - Op(R) u` for every tempered distribution `u`,
  with `R` of any prescribed order.
* `TauCeti.Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeTempered`: interior regularity on the
  Besov scale, for all `1 ≤ p, q ≤ ∞`: if `u ∈ B^r_{p,q}` and `Op(c) u ∈ B^s_{p,q}`, then
  `ψ u ∈ B^{s + m}_{p,q}`, by the Besov mapping of symbols with uniform estimates
  (`TemperedDistribution.MemBesov.quantizeTempered`). For an elliptic scalar symbol and a scalar
  tempered distribution `u`, the hypothesis `u ∈ B^r_{p,q}` can be dropped
  (`TauCeti.Symbol.IsEllipticAbove.memBesov_smulLeftCLM_of_memBesov_quantizeTempered`).
* `TauCeti.Symbol.memLittleBesov_smulLeftCLM_of_memLittleBesov_quantizeTempered`: interior
  regularity on the little Besov spaces `b^s_{p,∞}`, the closures of the Schwartz functions in
  `B^s_{p,∞}`: if `u ∈ b^r_{p,∞}` and `Op(c) u ∈ b^s_{p,∞}`, then `ψ u ∈ b^{s + m}_{p,∞}`, by the
  little Besov mapping (`TemperedDistribution.MemLittleBesov.quantizeTempered`). The a priori
  regularity of `u` is asked in a little space because the remainder `Op(R) u` gains orders but
  stays in the closure of the Schwartz functions only if `u` does.
* `TauCeti.Symbol.exists_norm_besov_le_of_toDistr_eq_smulLeftCLM`: the interior estimate
  `‖ψ u‖_{B^{s + m}_{p,q}} ≤ C (‖Op(c) u‖_{B^s_{p,q}} + ‖u‖_{B^r_{p,q}})` for `u ∈ B^r_{p,q}` with
  `Op(c) u ∈ B^s_{p,q}`, for all real `r` and `s`, by the quantization on Besov spaces
  (`TauCeti.Symbol.quantizeBesov`).
* `TauCeti.Symbol.memBesov_smulLeftCLM_of_memBesov_quantizeSobolev`: interior regularity of
  systems on the Besov scale, for finite-dimensional complex inner product spaces `V` and `W` and
  all `1 ≤ p, q ≤ ∞`: if `u ∈ H^r(ℝⁿ; V)` and `Op(c) u ∈ B^s_{p,q}`, then
  `ψ u ∈ B^{s + m}_{p,q}`. It runs on the parametrix identity on `H^r`. The operator `Op(ψ b)` acts
  on the Besov scale through its scalar entries
  (`TauCeti.Symbol.memBesov_toDistr_quantizeSobolev`), and the remainder `R` is smoothing, so
  `Op(R)` maps `H^r` into every Besov space
  (`TauCeti.Symbol.IsSmoothing.memBesov_toDistr_quantizeSobolev`).
* `TauCeti.Symbol.exists_norm_besov_le_of_toDistr_eq_quantizeSobolev`: the interior estimate of
  systems on the Besov scale,
  `‖ψ w‖_{B^{s + m}_{p,q}} ≤ C (‖Op(c) w‖_{B^s_{p,q}} + ‖w‖_{B^r_{p,q}})` for `w ∈ H^t(ℝⁿ; V)` with
  `w ∈ B^r_{p,q}` and `Op(c) w ∈ B^s_{p,q}`, with `C` independent of the order `t`. On the Besov
  scale the operators `Op(ψ b)` and `Op(R)` act through the scalar quantizations of their entries
  (`TauCeti.Symbol.quantizeBesov`), and `ψ w` is reassembled from its coordinates.
* `TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeTempered`: interior regularity on
  `H^{s,p}`, `1 < p < ∞`, for scalar tempered distributions: if `u ∈ H^{r,p}` and
  `Op(c) u ∈ H^{s,p}`, then `ψ u ∈ H^{s + m,p}`. It rests on the `H^{s,p}` mapping of `Op(a)` on
  tempered distributions (`TemperedDistribution.MemSobolev.quantizeTempered`), read off from the
  operator `TauCeti.Symbol.quantizeUniformBesselPotentialSpace`, which is `Op(a)` on the tempered
  distributions of the elements of `H^{s,p}`
  (`TauCeti.Symbol.HasBesselPotentialSpaceExtension.toDistr_quantizeUniformBesselPotentialSpace`).
* `TauCeti.Symbol.postcomp_toDistr_quantizeUniformBesselPotentialSpace`: for a symbol `a` with
  values in `V →L[ℂ] W` and compact spatial support, the component `ℓ ∘ Op(a) u` of its
  quantization on `H^{s,p}`, `1 < p < ∞`, is the sum of the scalar quantizations of the entries
  `ℓ ∘ a ∘ e_j` applied to the coordinates of `u`, the `H^{s,p}` form of
  `TauCeti.Symbol.postcomp_toDistr_quantizeSobolev`. It rests on
  `TauCeti.Symbol.quantizeUniformBesselPotentialSpace_map`.
* `TauCeti.Symbol.memSobolev_smulLeftCLM_of_memSobolev_quantizeSobolev_of_one_lt` and
  `TauCeti.Symbol.memLittleBesov_smulLeftCLM_of_memLittleBesov_quantizeSobolev`: interior
  regularity of systems on `H^{s,p}`, `1 < p < ∞`, and on the little Besov spaces `b^s_{p,∞}`,
  `1 ≤ p ≤ ∞`: if `u ∈ H^r(ℝⁿ; V)` and `Op(c) u` lies in `H^{s,p}` (respectively `b^s_{p,∞}`),
  then so does `ψ u` at the order `s + m`. As on the Besov scale, `Op(ψ b)` acts through its scalar
  entries (`TauCeti.Symbol.memSobolev_toDistr_quantizeSobolev_of_one_lt`,
  `TauCeti.Symbol.memLittleBesov_toDistr_quantizeSobolev`), and `Op(R) u` lies in every space of
  either scale (`TauCeti.Symbol.IsSmoothing.memLittleBesov_toDistr_quantizeSobolev` for the
  little Besov spaces). Since the a priori regularity is only `u ∈ H^r`, no little Besov
  regularity of `u` is needed here.

## The local parametrix

Let `q(x, ξ) = ψ(x) b(x, ξ)`. Each term of the formal composition `q # p` is `ψ` times the
corresponding term of `b # a`
(`TauCeti.Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq`): the frequency derivatives of
`q` carry the factor `ψ(x)`, and near the support of `ψ` the position derivatives of `p` are those
of `a`. With the asymptotic expansion of the composition symbol, `q # p` therefore agrees with
`ψ(x)` up to symbols of every order (`TauCeti.Symbol.isSmoothing_sharp_sub_ofSpatial`):

`q # p = ψ + R` with `R` smoothing.

On Bessel-potential spaces `Op(q # p) = Op(q) ∘ Op(p)` (`TauCeti.Symbol.quantizeSobolev_sharp`)
and `Op(ψ)` is the multiplication by `ψ` (`TauCeti.Symbol.quantizeSobolev_ofSpatial_smul`), so

`ψ u = Op(q) (Op(p) u) - Op(R) u`.

The operator `Op(q)` maps `H^s` to `H^{s + m}`, and `Op(R)` maps `H^r` to `H^{s + m}` since `R`
has order `r - (s + m)`. Both statements follow, and the same identity on `H^{r,p}`
(`TauCeti.Symbol.toDistr_quantizeUniformBesselPotentialSpace_sharp`,
`TauCeti.Symbol.toDistr_quantizeUniformBesselPotentialSpace_ofSpatial_smul_id`) gives the `Lᵖ`
versions. On tempered distributions the identity follows from
`TauCeti.Symbol.quantizeTempered_sharp` and `TauCeti.Symbol.quantizeTempered_ofSpatial_smul_id`.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (4.6)–(4.11), and Lecture II, (3.1)–(3.8) (the `Lᵖ` estimates by the same parametrix
  argument); Lecture I, (3.32)–(3.34) (pseudodifferential operators on the Zygmund spaces, for the
  Besov version).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Filter Finset Set TemperedDistribution
open scoped Topology BesselPotentialSpace SchwartzMap ContDiff ENNReal

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ}

/-! ### The norm bound of the estimates -/

section NormBound

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

end NormBound

/-! ### The remainder of the local parametrix -/

section Remainder

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

end Remainder

/-! ### Interior regularity -/

section Regularity

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

variable {a : Symbol n V W m} {b : Symbol n W V (-m)} {ψ : 𝓢(CoordinateSpace n, ℂ)}
  {p : Symbol n V W m}

end Regularity

/-! ### Interior regularity of systems on Besov spaces -/

section SystemBesov

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [FiniteDimensional ℂ W] {a c : Symbol n V W m} {b : Symbol n W V (-m)}
  {ψ : 𝓢(CoordinateSpace n, ℂ)} {φ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)]

end SystemBesov

/-! ### Interior regularity on `H^{s,p}` -/

section BesselPotentialSpace

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [CompleteSpace W] {a : Symbol n V W m} {b : Symbol n W V (-m)} {ψ : 𝓢(CoordinateSpace n, ℂ)}
  {c : Symbol n V W m} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end BesselPotentialSpace

/-! ### Interior regularity on tempered distributions and Besov spaces -/

section Tempered

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {a : Symbol n ℂ ℂ m}
  {b : Symbol n ℂ ℂ (-m)} {ψ : 𝓢(CoordinateSpace n, ℂ)} {c : Symbol n ℂ ℂ m}

variable {φ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **`Op(a)` on `H^{s,p}` is `Op(a)` on tempered distributions.** Let `p < ∞`, and let the scalar
symbol `a` have the extension property on `H^{·,p}`, for instance because it has compact spatial
support and `1 < p` (`TauCeti.Symbol.HasCompactSpatialSupport.hasBesselPotentialSpaceExtension`).
Then the operator `Op(a) : H^{s,p} → H^{s - m,p}` sends every `u ∈ H^{s,p}` to `Op(a)` of its
tempered distribution. For `p = 2` this is `TauCeti.Symbol.toDistr_eq_quantizeTempered`. -/
theorem HasBesselPotentialSpaceExtension.toDistr_quantizeUniformBesselPotentialSpace
    {a : Symbol n ℂ ℂ m} {ha : a.IsUniform} (h : a.HasBesselPotentialSpaceExtension ha p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {s : ℝ} (u : H^{s, p}(CoordinateSpace n, ℂ)) :
    (a.quantizeUniformBesselPotentialSpace ha s p u).toDistr =
      quantizeTempered ℂ a ha u.toDistr := by
  rw [h.toDistr_quantizeUniformBesselPotentialSpace_eq_of_forall hp_top
    (quantizeTempered ℂ a ha ∘L BesselPotentialSpace.toDistrCLM _ ℂ s p) fun v ↦ by
      simp [BesselPotentialSpace.toDistrCLM_apply, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]]
  simp [BesselPotentialSpace.toDistrCLM_apply]

end Tempered

/-! ### Matrix-valued symbols on `H^{s,p}` -/

section MatrixBesselPotential

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [FiniteDimensional ℂ W] {a : Symbol n V W m} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Components of a matrix-valued quantization on `H^{s,p}`.** Let `1 < p < ∞`. For a functional
`ℓ` on `W` and a basis `(e_j)` of `V` with dual basis `(c_j)`, the component `ℓ ∘ Op(a) u` of the
quantization on `H^{s,p}` of a symbol `a` with compact spatial support is the sum over `j` of the
scalar quantizations of the entries `ℓ ∘ a ∘ e_j`, applied to the coordinates `c_j u`. This is the
`H^{s,p}` form of `TauCeti.Symbol.postcomp_toDistr_quantizeSobolev`. -/
theorem postcomp_toDistr_quantizeUniformBesselPotentialSpace (ha : a.HasCompactSpatialSupport)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V)
    (ℓ : W →L[ℂ] ℂ) {s : ℝ}
    (u : H^{s, p}(CoordinateSpace n, V)) :
    PointwiseConvergenceCLM.postcomp _ ℓ
        (a.quantizeUniformBesselPotentialSpace ha.isUniform s p u).toDistr =
      ∑ j, quantizeTempered ℂ (a.map (entryMap ℓ (b j))) (ha.map _).isUniform
        (PointwiseConvergenceCLM.postcomp _ (b.coord j).toContinuousLinearMap u.toDistr) := by
  -- The term of `u = ∑ⱼ (c_j u) e_j` along `e_j` contributes the scalar quantization of the entry
  -- `ℓ ∘ a ∘ e_j`.
  have h (j : ι) : PointwiseConvergenceCLM.postcomp _ ℓ
      (a.quantizeUniformBesselPotentialSpace ha.isUniform s p
        (BesselPotentialSpace.postcomp _ s p (ContinuousLinearMap.toSpanSingleton ℂ (b j))
          (BesselPotentialSpace.postcomp _ s p (b.coord j).toContinuousLinearMap u))).toDistr =
      quantizeTempered ℂ (a.map (entryMap ℓ (b j))) (ha.map _).isUniform
        (PointwiseConvergenceCLM.postcomp _ (b.coord j).toContinuousLinearMap u.toDistr) := by
    have hj := congrArg (fun L ↦
        (L (BesselPotentialSpace.postcomp _ s p (b.coord j).toContinuousLinearMap u)).toDistr)
      (quantizeUniformBesselPotentialSpace_map ha hp hp_top ℓ _ (entryMap_apply ℓ (b j)) s)
    simp only [ContinuousLinearMap.comp_apply] at hj
    rw [← BesselPotentialSpace.toDistr_postcomp, ← hj,
      ((ha.map _).hasBesselPotentialSpaceExtension hp
        hp_top).toDistr_quantizeUniformBesselPotentialSpace hp_top,
      BesselPotentialSpace.toDistr_postcomp]
  conv_lhs => rw [← BesselPotentialSpace.sum_postcomp_toSpanSingleton_coord b u]
  rw [map_sum, ← _root_.BesselPotentialSpace.toDistrCLM_apply, map_sum, map_sum]
  simp only [_root_.BesselPotentialSpace.toDistrCLM_apply, h]

end MatrixBesselPotential

/-! ### Interior regularity of systems on `H^{s,p}` and little Besov spaces -/

section SystemTempered

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [FiniteDimensional ℂ W] {a c : Symbol n V W m} {b : Symbol n W V (-m)}
  {ψ : 𝓢(CoordinateSpace n, ℂ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

end SystemTempered

end Symbol

end TauCeti
