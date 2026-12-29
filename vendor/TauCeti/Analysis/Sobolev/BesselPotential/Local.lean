/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/BesselPotential/Local.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.LocalRegularity
public import TauCeti.Analysis.Distribution.MicrolocalRegularity
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered
import TauCeti.Analysis.Distribution.ChangeOfVariables.Tempered
import TauCeti.Analysis.Distribution.OfFun
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.Sobolev.BesselPotential.ChangeOfVariables
import TauCeti.Analysis.Sobolev.BesselPotential.Conjugation
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.MatrixMultiplier

/-!
# Local `H^{s,p}` regularity of distributions

Let `T` be a complex distribution on an open subset `Ω` of a finite-dimensional real inner product
space `E`. This file measures the regularity of `T` near a point on the `Lᵖ` scale of Mathlib's
Bessel-potential spaces `H^{s,p}(E)`: `T` is `H^{s,p}` near `x`
(`Distribution.IsLocallyMemSobolevAt s p T x`) when, for some neighbourhood `U ⊆ Ω` of `x`, every
cut-off distribution `φ T` with `φ` a test function supported in `U` lies in `H^{s,p}`. Here
`φ T` is the tempered distribution `Distribution.cutoffTempered T φ`. This is the local space
`H^{s,p}_loc` in which elliptic regularity on the `Lᵖ` scale is stated.

For `p = 2` the notion agrees with the Fourier description `Distribution.IsLocallySobolevAt` used
for the `H^s` wave front set (`Distribution.isLocallyMemSobolevAt_two_iff`).

It can be tested with a single cutoff: for `1 < p < ∞`, `T` is `H^{s,p}` near `x` exactly when
`φ T ∈ H^{s,p}` for some test function `φ` with `φ x ≠ 0`
(`Distribution.isLocallyMemSobolevAt_iff_exists_memSobolev_cutoffTempered`), since test functions
multiply `H^{s,p}` into itself (`TemperedDistribution.MemSobolev.smulLeftCLM_testFunction`).
Conversely, if `T` is `H^{s,p}` near every point of the support of `χ`, then `χ T ∈ H^{s,p}`
(`Distribution.memSobolev_cutoffTempered_of_forall_isLocallyMemSobolevAt`). A tempered
distribution in `H^{s,p}`, and its real part, are `H^{s,p}` near every point of `Ω`
(`TemperedDistribution.MemSobolev.isLocallyMemSobolevAt_toDistribution`,
`TemperedDistribution.MemSobolev.isLocallyMemSobolevAt_re_toDistribution`).

Smooth multiples preserve the notion (`Distribution.IsLocallyMemSobolevAt.smulLeftCLM`), and for
`1 < p < ∞` each derivative costs one order (`Distribution.IsLocallyMemSobolevAt.lineDerivOp`,
`Distribution.IsLocallyMemSobolevAt.iteratedLineDerivOp`). Hence a differential operator of order
at most `k` maps `H^{s,p}_loc` to `H^{s - k,p}_loc`
(`Distribution.IsLocallyMemSobolevAt.sum_smul_smulLeftCLM_iteratedLineDerivOp`).
Nonzero scalar multiples preserve it too, so the local regularity of a regular distribution
`Distribution.ofFun Ω f μ` does not depend on the add Haar measure `μ`
(`Distribution.isLocallyMemSobolevAt_ofFun_iff_volume`).

For `1 < p < ∞` the notion is invariant under smooth changes of variables: if `e` is a smooth open
partial homeomorphism of `E` with smooth inverse, the pullback `e^* T`
(`Distribution.compCLMOfOpenPartialHomeomorph`) is `H^{s,p}` near `x` exactly when `T` is
`H^{s,p}` near `e x` (`Distribution.isLocallyMemSobolevAt_compCLMOfOpenPartialHomeomorph_iff`).
Near `x`, `e^* T` is the tempered pullback `Φ^* (χ T)` along a bijection `Φ` of `E` whose
derivatives are bounded, for a cutoff `χ` supported near `e x`
(`Distribution.exists_restrictCLM_compCLMOfOpenPartialHomeomorph_eq_toDistribution`), and `Φ^*`
preserves `H^{s,p}` (`TemperedDistribution.MemSobolev.compCLM_of_norm_iteratedFDeriv_le_natCeil`).
Since chart transitions are such maps `e`, this is the invariance needed to define `H^{s,p}_loc` on
a manifold chart by chart. The restriction to an open subset `Ω' ≤ Ω` is `H^{s,p}` near a point of
`Ω'` exactly when `T` is (`Distribution.isLocallyMemSobolevAt_restrictCLM_iff`). Being `H^{s,p}`
near a point is thus an invariant notion of local regularity
(`Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt`), and the converse direction of
the change of variables comes from the general argument
(`Distribution.IsInvariantLocalRegularity.compCLMOfOpenPartialHomeomorph_iff`).

Every distribution has finite order on this scale: for `1 < p < ∞`, every
cut-off distribution `φ T` lies in some `H^{s,p}`
(`Distribution.exists_memSobolev_cutoffTempered_of_one_lt`), and for a compact `K ⊆ Ω` there is an
`s` with `T` being `H^{s,p}` near every point of `K`
(`Distribution.exists_forall_isLocallyMemSobolevAt`). This is the starting point of elliptic
regularity on the `Lᵖ` scale, whose parametrix argument improves a distribution already known to
lie in some `H^{r,p}`. It rests on a whole-space statement about Schwartz multiples of
distributions of finite `L²` order:

* `TemperedDistribution.MemSobolev.memSobolev_neg_two_mul_smulLeftCLM`: if `f ∈ H^s = H^{s,2}`
  and `n < 2 (s + 2k)`, where `n = dim E`, then `ψ f ∈ H^{-2k,p}` for every Schwartz function
  `ψ` and every `1 < p < ∞`.

## Finite order

Write `J^r` for the Bessel potential `TemperedDistribution.besselPotential` of order `r`. The
distribution `v = J^{-2k} f` lies in `H^{s + 2k}` with `2 (s + 2k) > n`, so by the Sobolev
embedding it is an `L²` function agreeing almost everywhere with a bounded continuous function
(`TemperedDistribution.MemSobolev.exists_zeroAtInftyContinuousMap_ae_eq`). Hence `ψ v` lies in
every `Lᵖ` for every Schwartz function `ψ`: Hölder's inequality pairs `ψ ∈ Lᵖ` with `v ∈ L^∞`.

Then `f = J^{2k} v = (J²)^k v`, with `J² = 1 - (2π)⁻² Δ`
(`TemperedDistribution.besselPotential_two_eq_sub_laplacian`). The Leibniz rule
`ψ ∂_w g = ∂_w (ψ g) - (∂_w ψ) g` shows that if every Schwartz multiple of `g` lies in `H^{r,p}`,
then every Schwartz multiple of `∂_w g` lies in `H^{r - 1,p}`, since `∂_w` maps `H^{r,p}` to
`H^{r - 1,p}` for `1 < p < ∞` (`TemperedDistribution.memSobolev_smulLeftCLM_lineDerivOp`). Each
factor `J²` therefore costs two orders
(`TemperedDistribution.memSobolev_smulLeftCLM_besselPotential_two`), and `k` of them give the order
`-2k`.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture II (the spaces `H^{s,p}` and elliptic regularity on them).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §1
  (invariance of `H^s` under diffeomorphisms, and the local Sobolev spaces on manifolds).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Appendix B.1 (`H^s_loc` is invariant under diffeomorphisms).
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace TestFunction Module LineDeriv
open scoped ENNReal Topology SchwartzMap Distributions LineDeriv

namespace TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

end TemperedDistribution

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A complex distribution `T` on `Ω` is **`H^{s,p}` near `x`** if `x` has a neighbourhood
`U ⊆ Ω` such that the cut-off distribution `φ T` lies in the Bessel-potential space `H^{s,p}` for
every test function `φ` supported in `U`. This is membership of `T` in `H^{s,p}_loc` near `x`. -/
def IsLocallyMemSobolevAt (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : 𝓓'(Ω, ℂ)) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, U ⊆ Ω ∧
    ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ U → TemperedDistribution.MemSobolev s p (T.cutoffTempered φ)

variable {s : ℝ} {T : 𝓓'(Ω, ℂ)} {x : E}

/-- Unfolds `IsLocallyMemSobolevAt` into its neighbourhood and the regularity of the cut-off
distributions. -/
theorem isLocallyMemSobolevAt_iff : T.IsLocallyMemSobolevAt s p x ↔ ∃ U ∈ 𝓝 x, U ⊆ Ω ∧
    ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ U → TemperedDistribution.MemSobolev s p (T.cutoffTempered φ) :=
  Iff.rfl

/-- A distribution can only be `H^{s,p}` near points of its domain. -/
theorem IsLocallyMemSobolevAt.mem (h : T.IsLocallyMemSobolevAt s p x) : x ∈ Ω :=
  let ⟨_, hU, hUΩ, _⟩ := h
  hUΩ (mem_of_mem_nhds hU)

/-- The set of points near which a distribution is `H^{s,p}` is open. -/
theorem isOpen_setOf_isLocallyMemSobolevAt (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : 𝓓'(Ω, ℂ)) :
    IsOpen {x : E | T.IsLocallyMemSobolevAt s p x} := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨U, hU, hUΩ, hT⟩ ↦ ?_
  filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy using ⟨U, hy, hUΩ, hT⟩

/-- The zero distribution is `H^{s,p}` near every point of its domain. -/
@[simp]
theorem isLocallyMemSobolevAt_zero_iff :
    (0 : 𝓓'(Ω, ℂ)).IsLocallyMemSobolevAt s p x ↔ x ∈ Ω := by
  refine ⟨IsLocallyMemSobolevAt.mem, fun hx ↦ ⟨Ω, Ω.isOpen.mem_nhds hx, subset_rfl, fun φ _ ↦ ?_⟩⟩
  rw [cutoffTempered_zero]
  exact TemperedDistribution.memSobolev_fun_zero E ℂ s p

/-- A scalar multiple of a distribution `H^{s,p}` near `x` is `H^{s,p}` near `x`. -/
theorem IsLocallyMemSobolevAt.smul (h : T.IsLocallyMemSobolevAt s p x) (c : ℂ) :
    (c • T).IsLocallyMemSobolevAt s p x :=
  let ⟨U, hU, hUΩ, hT⟩ := h
  ⟨U, hU, hUΩ, fun φ hφ ↦ by simpa using (hT φ hφ).smul c⟩

/-- The sum of two distributions `H^{s,p}` near `x` is `H^{s,p}` near `x`. -/
theorem IsLocallyMemSobolevAt.add {S : 𝓓'(Ω, ℂ)} (hS : S.IsLocallyMemSobolevAt s p x)
    (hT : T.IsLocallyMemSobolevAt s p x) : (S + T).IsLocallyMemSobolevAt s p x :=
  let ⟨U, hU, hUΩ, hSU⟩ := hS
  let ⟨V, hV, _, hTV⟩ := hT
  ⟨U ∩ V, inter_mem hU hV, inter_subset_left.trans hUΩ, fun φ hφ ↦ by
    simpa using (hSU φ (hφ.trans inter_subset_left)).add (hTV φ (hφ.trans inter_subset_right))⟩

section Operations

open scoped ContDiff

/-- A smooth multiple `g T` of a distribution `H^{s,p}` near `x` is `H^{s,p}` near `x`. -/
theorem IsLocallyMemSobolevAt.smulLeftCLM (h : T.IsLocallyMemSobolevAt s p x) {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) : (Distribution.smulLeftCLM Ω ℂ ⊤ g T).IsLocallyMemSobolevAt s p x :=
  exists_mem_nhds_forall_cutoffTempered_smulLeftCLM (P := TemperedDistribution.MemSobolev s p) h hg

end Operations

/-! ### Testing with cutoffs -/

/-- Let `1 < p < ∞`. Multiplying a tempered distribution in `H^{s,p}` by a test function keeps it
in `H^{s,p}`. -/
theorem _root_.TemperedDistribution.MemSobolev.smulLeftCLM_testFunction {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (hp : 1 < p)
    (hp_top : p ≠ ∞) {u : 𝓢'(E, F)} (hu : TemperedDistribution.MemSobolev s p u) (ψ : 𝓓(Ω, ℂ)) :
    TemperedDistribution.MemSobolev s p (TemperedDistribution.smulLeftCLM F (ψ : E → ℂ) u) := by
  simpa using hu.smulLeftCLM_schwartzMap hp hp_top (TestFunction.toSchwartzMapCLM ℂ ψ)

/-- **Testing with one cutoff.** Let `1 < p < ∞`. A distribution is `H^{s,p}` near `x` exactly
when `φ T ∈ H^{s,p}` for some test function `φ` with `φ x ≠ 0`. Indeed `φ` does not vanish near
`x`, so for a cutoff `χ` equal to one near `x` and supported there, `χ T = (χ / φ) (φ T)`. -/
theorem isLocallyMemSobolevAt_iff_exists_memSobolev_cutoffTempered (hp : 1 < p) (hp_top : p ≠ ∞) :
    T.IsLocallyMemSobolevAt s p x ↔
      ∃ φ : 𝓓(Ω, ℂ), φ x ≠ 0 ∧ TemperedDistribution.MemSobolev s p (T.cutoffTempered φ) :=
  exists_mem_nhds_forall_cutoffTempered_iff_exists_ne_zero
    (P := TemperedDistribution.MemSobolev s p) fun _ ψ hu ↦ hu.smulLeftCLM_testFunction hp hp_top ψ

/-- For `p = 2`, being `H^{s,2}` near `x` is the Fourier description
`Distribution.IsLocallySobolevAt` of being `H^s` near `x`. -/
theorem isLocallyMemSobolevAt_two_iff :
    T.IsLocallyMemSobolevAt s 2 x ↔ T.IsLocallySobolevAt s x :=
  (isLocallyMemSobolevAt_iff_exists_memSobolev_cutoffTempered ENNReal.one_lt_two
    ENNReal.ofNat_ne_top).trans isLocallySobolevAt_iff_exists_memSobolev_cutoffTempered.symm

/-! ### Restrictions, tempered distributions and changes of variables -/

section ChangeOfVariables

/-- At a point of an open subset `Ω' ≤ Ω`, the restriction `T|_{Ω'}` is `H^{s,p}` exactly where
`T` is. -/
theorem isLocallyMemSobolevAt_restrictCLM_iff {Ω' : Opens E} (h : Ω' ≤ Ω) (hx : x ∈ Ω') :
    (restrictCLM T : 𝓓'(Ω', ℂ)).IsLocallyMemSobolevAt s p x ↔ T.IsLocallyMemSobolevAt s p x := by
  constructor
  · -- A cutoff on `Ω` supported in `U ⊆ Ω'` is a cutoff on `Ω'`, extended by zero.
    rintro ⟨U, hU, hUΩ', hT⟩
    refine ⟨U, hU, hUΩ'.trans h, fun φ hφ ↦ ?_⟩
    let φ' : 𝓓(Ω', ℂ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ.trans hUΩ'⟩
    have hφ' : monoCLM ℝ φ' = φ := by
      ext y
      simp [φ', h]
    simpa [cutoffTempered_restrictCLM, hφ'] using hT φ' hφ
  · rintro ⟨U, hU, -, hT⟩
    refine ⟨U ∩ Ω', inter_mem hU (Ω'.isOpen.mem_nhds hx), inter_subset_right, fun φ hφ ↦ ?_⟩
    rw [cutoffTempered_restrictCLM]
    exact hT _ (by simpa [h] using hφ.trans inter_subset_left)

/-- For `1 < p < ∞`, a tempered distribution in `H^{s,p}`, restricted to `Ω`, is `H^{s,p}` near
every point of `Ω`: its cut-offs are its products with test functions. -/
theorem _root_.TemperedDistribution.MemSobolev.isLocallyMemSobolevAt_toDistribution (hp : 1 < p)
    (hp_top : p ≠ ∞) {u : 𝓢'(E, ℂ)} (hu : TemperedDistribution.MemSobolev s p u) (hx : x ∈ Ω) :
    (TemperedDistribution.toDistribution Ω u).IsLocallyMemSobolevAt s p x :=
  ⟨Ω, Ω.isOpen.mem_nhds hx, subset_rfl, fun φ _ ↦ by
    rw [cutoffTempered_toDistribution]
    exact hu.smulLeftCLM_testFunction hp hp_top φ⟩

variable {e : OpenPartialHomeomorph E E} {U : Opens E}
  {he : ContDiffOn ℝ (⊤ : ℕ∞) e e.source} {he' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target}
  {hU : (U : Set E) ⊆ e.source} {hUΩ : MapsTo e U Ω}

/-- **Pulling back preserves local `H^{s,p}` regularity.** Let `1 < p < ∞`. If `T` is `H^{s,p}`
near `e x`, then its pullback `e^* T` along `e` is `H^{s,p}` near `x`. -/
theorem IsLocallyMemSobolevAt.compCLMOfOpenPartialHomeomorph (hp : 1 < p) (hp_top : p ≠ ∞)
    (hx : x ∈ U) (hT : T.IsLocallyMemSobolevAt s p (e x)) :
    (compCLMOfOpenPartialHomeomorph e he he' hU hUΩ T).IsLocallyMemSobolevAt s p x := by
  -- `φ T ∈ H^{s,p}` for every test function `φ` supported in a neighbourhood `W` of `e x`.
  obtain ⟨W, hW, -, hWT⟩ := hT
  -- On a neighbourhood `N` of `x`, `e^* T` is a tempered pullback `Φ^* (χ T)` with `χ` in `W`.
  obtain ⟨Φ, hΦ, hΨ, N, hNU, χ, hΦb, hΨb, hxN, hχW, hT⟩ :=
    exists_restrictCLM_compCLMOfOpenPartialHomeomorph_eq_toDistribution he he' hU hUΩ hx hW T
  rw [← isLocallyMemSobolevAt_restrictCLM_iff hNU hxN, hT]
  exact ((hWT χ hχW).compCLM_of_norm_iteratedFDeriv_le_natCeil hp hp_top hΦ hΨ
    (fun n hn _ ↦ hΦb n hn) (fun n hn _ ↦ hΨb n hn)).isLocallyMemSobolevAt_toDistribution hp
    hp_top hxN

/-- Being `H^{s,p}` near a point is a notion of local regularity: it is open and linear. -/
theorem isLocalRegularity_isLocallyMemSobolevAt (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsLocalRegularity fun (Ω : Opens E) (T : 𝓓'(Ω, ℂ)) x ↦ T.IsLocallyMemSobolevAt s p x where
  isOpen_setOf _ T := isOpen_setOf_isLocallyMemSobolevAt s p T
  zero hx := isLocallyMemSobolevAt_zero_iff.2 hx
  add hS hT := hS.add hT
  smul c hT := hT.smul c

variable (s) in
/-- For `1 < p < ∞`, being `H^{s,p}` near a point is an invariant notion of local regularity: it is
open, linear, preserved by smooth multiples and pullback along smooth changes of variables, and
unchanged by restriction to smaller open sets. -/
theorem isInvariantLocalRegularity_isLocallyMemSobolevAt (hp : 1 < p) (hp_top : p ≠ ∞) :
    IsInvariantLocalRegularity
      fun (Ω : Opens E) (T : 𝓓'(Ω, ℂ)) x ↦ T.IsLocallyMemSobolevAt s p x where
  toIsLocalRegularity := isLocalRegularity_isLocallyMemSobolevAt s p
  smulLeftCLM hg hT := hT.smulLeftCLM hg
  restrictCLM_iff h _ _ hx := isLocallyMemSobolevAt_restrictCLM_iff h hx
  compCLMOfOpenPartialHomeomorph _ _ _ _ _ _ hx hT :=
    hT.compCLMOfOpenPartialHomeomorph hp hp_top hx

/-- **Local `H^{s,p}` regularity is invariant under changes of variables.** Let `1 < p < ∞`. The
pullback `e^* T` of a distribution `T` along `e` is `H^{s,p}` near a point `x ∈ U` exactly when
`T` is `H^{s,p}` near `e x`. -/
theorem isLocallyMemSobolevAt_compCLMOfOpenPartialHomeomorph_iff (hp : 1 < p) (hp_top : p ≠ ∞)
    (hx : x ∈ U) :
    (compCLMOfOpenPartialHomeomorph e he he' hU hUΩ T).IsLocallyMemSobolevAt s p x ↔
      T.IsLocallyMemSobolevAt s p (e x) :=
  (isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top).compCLMOfOpenPartialHomeomorph_iff
    hx

end ChangeOfVariables

end Distribution
