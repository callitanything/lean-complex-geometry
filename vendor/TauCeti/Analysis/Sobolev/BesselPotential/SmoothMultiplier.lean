/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/BesselPotential/SmoothMultiplier.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Multiplication by functions with bounded derivatives on `H^{k,p}(ℝⁿ)`

Let `g` be a scalar function whose iterated derivatives of order at most `|k|` are bounded. For
`1 < p < ∞`, multiplication by `g` maps the Bessel-potential space `H^{k,p}` of integer order `k`,
positive or negative, into itself: if a tempered distribution `f` lies in `H^{k,p}`, then so does
`g f`. For `k ≥ 0` this is `TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le`,
and for negative orders `TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le_neg`.
Here `g f` is Mathlib's `TemperedDistribution.smulLeftCLM`; if `g` does not have temperate growth,
`g f` is the junk value `0`.

Unlike multiplication by Schwartz functions, the multiplier need not decay. Typical examples are
smooth functions which outside a ball agree with a winding phase `(z / |z|) ^ m` or with a
coefficient of the angular form `dθ`, such as the reference fields of framed vortices on the plane.
These multipliers appear in the linear terms of nonlinear field equations on affine Sobolev spaces
centred at such a reference field. The same applies to scalar coefficients with bounded
derivatives, such as the coefficients of a differential operator.

Matrix-valued multipliers `A : E → (F →L[ℂ] G)` between finite-dimensional spaces, such as the
changes of frame of a vector bundle read in a chart, act on tempered distributions by
`TemperedDistribution.mulLeftCLM A`, which is `∑ᵢ bᵢ (gᵢ f)` for the coordinates `gᵢ` of `A` in a
basis `(bᵢ)` of `F →L[ℂ] G` (a junk value when `A` does not have temperate growth, since coordinates
without temperate growth contribute `0`). For `A` of class `C^{|k|}` with bounded derivatives up to
order `|k|`, the coordinates inherit the derivative bounds of `A`, so the scalar results give
`A f ∈ H^{k,p}(E, G)` for `f ∈ H^{k,p}(E, F)`. The closed graph theorem turns this into a bounded
operator `H^{k,p}(E, F) → H^{k,p}(E, G)`, and pointwise inverse frame changes of temperate growth
give mutually inverse operators, hence an isomorphism `H^{k,p}(E, F) ≃L[ℂ] H^{k,p}(E, G)`.

Both scalar results are proved by induction on `k`, starting from `H^{0,p} = Lᵖ`, which a
bounded `g` multiplies into itself (`TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_le`). Going
up, a distribution lies in `H^{k+1,p}` exactly when it lies in `Lᵖ` and its directional derivatives
lie in `H^{k,p}` (`TemperedDistribution.memSobolev_natCast_add_one_iff`, which uses `1 < p < ∞`).
By the Leibniz rule (`TemperedDistribution.lineDerivOp_smulLeftCLM`)
`∂_v (g f) = (∂_v g) f + g ∂_v f`, and both terms are of order `k`: `∂_v g` has bounded derivatives
up to order `k` and `f ∈ H^{k,p}`, while `∂_v f ∈ H^{k,p}`. Going down, a distribution lies in
`H^{-k-1,p}` exactly when it is `u + ∑ᵢ ∂ᵢ wᵢ` with `u` and `wᵢ` in `H^{-k,p}`
(`TemperedDistribution.memSobolev_sub_one_iff`). The Leibniz rule turns `g f` into
`g u - ∑ᵢ (∂ᵢ g) wᵢ + ∑ᵢ ∂ᵢ (g wᵢ)`, again of this form.

## Main results

* `TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_le`: an essentially bounded function
  multiplies `H^{0,p}` into itself, for every `1 ≤ p ≤ ∞`.
* `TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le`: a function with bounded
  derivatives up to order `k` multiplies `H^{k,p}` into itself, for `1 < p < ∞`.
* `TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le_neg`: the same for the
  negative order `H^{-k,p}`.
* `TemperedDistribution.MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le_intCast`: the two
  combined, for `H^{k,p}` with `k ∈ ℤ` and bounded derivatives up to order `|k|`.
* `TemperedDistribution.MemSobolev.mulLeftCLM_of_forall_smulLeftCLM`: a matrix-valued multiplier
  `A` preserves `H^{s,p}` if each scalar multiplier `ℓ ∘ A` does.
* `TemperedDistribution.MemSobolev.mulLeftCLM_of_norm_iteratedFDeriv_le_intCast`: for a
  matrix-valued `A` of class `C^{|k|}` with bounded derivatives up to order `|k|`,
  `TemperedDistribution.mulLeftCLM A` maps `H^{k,p}(E, F)` into `H^{k,p}(E, G)`, for `k ∈ ℤ` and
  `1 < p < ∞` (multiplication by `A` when `A` has temperate growth, and a junk value otherwise).
* `BesselPotentialSpace.smulLeftCLMOfNormIteratedFDerivLe`: multiplication by a scalar function
  with bounded derivatives up to order `k`, as a bounded operator on `H^{k,p}(E, F)` for `k ∈ ℕ`,
  with `Lᵖ` function the pointwise product
  (`BesselPotentialSpace.coeFn_inclusionLp_smulLeftCLMOfNormIteratedFDerivLe_ae_eq`).
* `BesselPotentialSpace.mulLeftCLM`: `TemperedDistribution.mulLeftCLM A` as a bounded operator
  `H^{k,p}(E, F) →L[ℂ] H^{k,p}(E, G)` (multiplication by `A` when `A` has temperate growth, and a
  junk value otherwise).
* `BesselPotentialSpace.mulLeftEquiv`: for pointwise inverse `A` and `B` of temperate growth with
  bounded derivatives, the isomorphism `H^{k,p}(E, F) ≃L[ℂ] H^{k,p}(E, G)`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, §5.2.3, Theorem 1 (the Leibniz formula for weak derivatives).
* J. Bergh and J. Löfström, *Interpolation Spaces*, Springer, 1976, §6.2 (the Bessel-potential
  spaces `H^{s,p}` and the isomorphisms `J^r : H^{s,p} → H^{s-r,p}`).
-/

public section

namespace TemperedDistribution

open MeasureTheory
open scoped SchwartzMap LineDeriv ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A bounded multiplier acts on `H^{0,p} = Lᵖ`.** If `g` is bounded almost everywhere, then
`g f ∈ H^{0,p}` for every `f ∈ H^{0,p}`. If `g` does not have temperate growth, `g f` is the junk
value `0`. -/
theorem MemSobolev.smulLeftCLM_of_norm_le [NormedSpace ℂ F] [CompleteSpace F] {g : E → ℂ} {C : ℝ}
    (hC : ∀ᵐ x, ‖g x‖ ≤ C) {f : 𝓢'(E, F)} (hf : MemSobolev 0 p f) :
    MemSobolev 0 p (smulLeftCLM F g f) := by
  obtain ⟨f', rfl⟩ := memSobolev_zero_iff.1 hf
  obtain ⟨v, hv, -⟩ := Lp.exists_smulLeftCLM_toTemperedDistribution_eq_and_norm_le hC f'
  rw [hv]
  exact memSobolev_zero_iff.2 ⟨_, rfl⟩

section Reduction

variable [NormedSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F] {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]

end Reduction

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Multipliers with bounded derivatives act on `H^{k,p}`.** Let `1 < p < ∞` and let `g` be a
function whose iterated derivatives of order at most `k` are bounded. Then `g f ∈ H^{k,p}` for
every `f ∈ H^{k,p}`. If `g` does not have temperate growth, `g f` is the junk value `0`. -/
theorem MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le (hp : 1 < p) (hp_top : p ≠ ∞) {k : ℕ}
    {g : E → ℂ} (hbd : ∀ n ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C) {f : 𝓢'(E, F)}
    (hf : MemSobolev k p f) : MemSobolev k p (smulLeftCLM F g f) := by
  induction k generalizing g f with
  | zero =>
    obtain ⟨C, hC⟩ := hbd 0 le_rfl
    rw [Nat.cast_zero] at hf ⊢
    exact hf.smulLeftCLM_of_norm_le (C := C) (.of_forall fun x ↦ by simpa using hC x)
  | succ k ih =>
    rw [Nat.cast_succ] at hf ⊢
    by_cases hg : g.HasTemperateGrowth
    swap
    · rw [smulLeftCLM_eq_zero_of_not_hasTemperateGrowth hg, zero_apply]
      exact mem_sobolevSubmodule.1 (sobolevSubmodule E F _ p).zero_mem
    have hf' := (memSobolev_natCast_add_one_iff hp hp_top).1 hf
    refine (memSobolev_natCast_add_one_iff hp hp_top).2 ⟨?_, fun v ↦ ?_⟩
    · obtain ⟨C, hC⟩ := hbd 0 (by omega)
      exact hf'.1.smulLeftCLM_of_norm_le (C := C) (.of_forall fun x ↦ by simpa using hC x)
    -- `∂_v (g f) = (∂_v g) f + g ∂_v f`, and `∂_v g` has bounded derivatives up to order `k`.
    rw [lineDerivOp_smulLeftCLM hg]
    exact (ih (hg.1.exists_bound_iteratedFDeriv_fderiv_apply (by simp) hbd v)
      (hf.mono_of_one_lt hp hp_top (by linarith))).add
      (ih (fun n hn ↦ hbd n (by omega)) (hf'.2 v))

/-- **Multipliers with bounded derivatives act on `H^{-k,p}`.** Let `1 < p < ∞` and let `g` be a
function whose iterated derivatives of order at most `k` are bounded. Then `g f ∈ H^{-k,p}` for
every `f ∈ H^{-k,p}`. If `g` does not have temperate growth, `g f` is the junk value `0`. -/
theorem MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le_neg (hp : 1 < p) (hp_top : p ≠ ∞)
    {k : ℕ} {g : E → ℂ} (hbd : ∀ n ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C) {f : 𝓢'(E, F)}
    (hf : MemSobolev (-k) p f) : MemSobolev (-k) p (smulLeftCLM F g f) := by
  induction k generalizing g f with
  | zero =>
    obtain ⟨C, hC⟩ := hbd 0 le_rfl
    rw [Nat.cast_zero, neg_zero] at hf ⊢
    exact hf.smulLeftCLM_of_norm_le (C := C) (.of_forall fun x ↦ by simpa using hC x)
  | succ k ih =>
    have hk : -((k + 1 : ℕ) : ℝ) = -k - 1 := by push_cast; ring
    rw [hk] at hf ⊢
    by_cases hg : g.HasTemperateGrowth
    swap
    · rw [smulLeftCLM_eq_zero_of_not_hasTemperateGrowth hg, zero_apply]
      exact mem_sobolevSubmodule.1 (sobolevSubmodule E F _ p).zero_mem
    -- Write `f = u + ∑ᵢ ∂ᵢ wᵢ` with `u` and `wᵢ` in `H^{-k,p}`. Then
    -- `g f = g u + ∑ᵢ (∂ᵢ (g wᵢ) - (∂ᵢ g) wᵢ)`, each of whose terms lies in `H^{-k-1,p}`.
    have hbd' : ∀ n ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C := fun n hn ↦ hbd n (by omega)
    obtain ⟨u, w, hu, hw, rfl⟩ :=
      (memSobolev_sub_one_iff hp hp_top (stdOrthonormalBasis ℝ E)).1 hf
    refine (memSobolev_sub_one_iff hp hp_top (stdOrthonormalBasis ℝ E)).2
      ⟨smulLeftCLM F g u - ∑ i, smulLeftCLM F (fun x ↦ fderiv ℝ g x (stdOrthonormalBasis ℝ E i))
        (w i), fun i ↦ smulLeftCLM F g (w i), ?_, fun i ↦ ih hbd' (hw i), ?_⟩
    · exact (ih hbd' hu).sub (MemSobolev.sum fun i _ ↦
        ih (hg.1.exists_bound_iteratedFDeriv_fderiv_apply (by simp) hbd _) (hw i))
    · simp only [map_add, map_sum, lineDerivOp_smulLeftCLM hg]
      rw [Finset.sum_add_distrib]
      abel

/-- **Multipliers with bounded derivatives act on `H^{k,p}` for every integer `k`.** Let
`1 < p < ∞` and let `g` be a function whose iterated derivatives of order at most `|k|` are
bounded. Then `g f ∈ H^{k,p}` for every `f ∈ H^{k,p}`. If `g` does not have temperate growth,
`g f` is the junk value `0`. -/
theorem MemSobolev.smulLeftCLM_of_norm_iteratedFDeriv_le_intCast (hp : 1 < p) (hp_top : p ≠ ∞)
    {k : ℤ} {g : E → ℂ} (hbd : ∀ n ≤ k.natAbs, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C)
    {f : 𝓢'(E, F)} (hf : MemSobolev k p f) : MemSobolev k p (smulLeftCLM F g f) := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact_mod_cast hf.smulLeftCLM_of_norm_iteratedFDeriv_le hp hp_top (by simpa using hbd)
  · push_cast at hf ⊢
    exact hf.smulLeftCLM_of_norm_iteratedFDeriv_le_neg hp hp_top (by simpa using hbd)

section Matrix

variable [FiniteDimensional ℂ F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [CompleteSpace G] [FiniteDimensional ℂ G]

end Matrix

end TemperedDistribution

namespace BesselPotentialSpace

open TemperedDistribution

open scoped SchwartzMap ENNReal

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [FiniteDimensional ℂ F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℤ}

variable [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]

end BesselPotentialSpace

namespace BesselPotentialSpace

open MeasureTheory
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {g : E → ℂ}

end BesselPotentialSpace
