/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/FunctionalSpaces/BesovSpace/Embedding.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.DyadicWeight
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Embeddings of inhomogeneous Besov spaces

This file establishes the fundamental continuous embeddings of the inhomogeneous Besov scale
`B^s_{p,q}` (`TauCeti.BesovSpace`): monotonicity in the smoothness and fine indices, the Bernstein
embedding in the integrability exponent, and the comparisons with the Lebesgue spaces `Lᵖ`.

## Main declarations

* `TemperedDistribution.MemBesov.mono` and `TauCeti.BesovSpace.inclusion`:
  `B^s_{p,q} ⊆ B^{s'}_{p,q'}` with norm at most `1` for `s' ≤ s` and `q ≤ q'`.
* `TemperedDistribution.MemBesov.of_lt` and `TauCeti.BesovSpace.inclusionOfLT`:
  `B^s_{p,q} ⊆ B^{s'}_{p,q'}` for `s' < s` and arbitrary `q, q'` (`q' ≠ 0` at the predicate level,
  `1 ≤ q, q'` for the bundled map), with norm at most `(1 - 2^{s' - s})⁻¹`.
* `TemperedDistribution.MemBesov.mono_exponent` and `TauCeti.BesovSpace.inclusionOfExponentLE`:
  the Bernstein embedding `B^s_{p,q} ⊆ B^{s - n (1/p - 1/r)}_{r,q}` for `p ≤ r` in dimension `n`,
  bounded uniformly in `s` and `q` (`TauCeti.BesovSpace.exists_norm_inclusionOfExponentLE_le`).
  The Fourier transform of each block `Δⱼ u` is carried by the ball of radius `2^j φ.rOut`, so
  Bernstein's inequality bounds its `Lʳ` norm by `C 2^{j n (1/p - 1/r)}` times its `Lᵖ` norm, with
  `C` independent of `j` and `u`.
* `MeasureTheory.Lp.memBesov` and `TauCeti.BesovSpace.ofLpCLM`: the continuous inclusion
  `Lᵖ ⊆ B^0_{p,∞}` for `1 ≤ p ≤ ∞`, bounded uniformly in `p`
  (`TauCeti.BesovSpace.exists_norm_ofLpCLM_le`).
* `TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_zero_one`: the endpoint embedding
  `B^0_{p,1} ⊆ Lᵖ` with `‖f‖_p ≤ ‖u‖`.
* `TauCeti.BesovSpace.toLpCLM`: the continuous inclusion `B^s_{p,q} ⊆ Lᵖ` for `s > 0`, with norm
  at most `(1 - 2^{-s})⁻¹`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Section 6.2.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Proposition 2.71.
* H. Triebel, *Theory of Function Spaces*, Sections 2.3 and 2.7.1.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

section MemBesov

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Strict monotonicity of the Besov scale.** `B^s_{p,q} ⊆ B^{s'}_{p,q'}` for `s' < s`, every
`q` and every `q' ≠ 0`: the weighted blocks for `s'` decay geometrically. -/
theorem MemBesov.of_lt {u : 𝓢'(E, F)} {s' : ℝ} {q' : ℝ≥0∞} (hu : u.MemBesov φ s p q)
    (hs : s' < s) (hq' : q' ≠ 0) : u.MemBesov φ s' p q' := by
  obtain ⟨f, hf, hmem⟩ := memBesov_iff.1 hu
  exact memBesov_iff.2 ⟨f, hf, hmem.two_rpow_mul_of_lt hs hq'⟩

end MemBesov

end TemperedDistribution

namespace TauCeti.BesovSpace

open TemperedDistribution

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

section Inclusion

variable {s' : ℝ} {q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]

end Inclusion

section PositiveSmoothness

open Filter

variable [Fact (1 ≤ q)]

end PositiveSmoothness

section Bernstein

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

variable [Fact (1 ≤ q)]

end Bernstein

section OfLp

end OfLp

end TauCeti.BesovSpace
