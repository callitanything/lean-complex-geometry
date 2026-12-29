/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/Wkp/BoundedMultiplication.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
public import TauCeti.Analysis.Calculus.ContDiff.BoundedDerivatives
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.InfinityMultiplication

/-!
# Multiplication and division by functions with bounded derivatives in `W^{k,p}(Ω)`

Let `Ω` be an open set, possibly unbounded, and let `ψ` be `Cᵏ` on `Ω` with derivatives of order
at most `k` bounded on `Ω`. Multiplication by `ψ` preserves `W^{k,p}(Ω)`
(`TauCeti.Wkp.exists_value_ae_eq_mul_of_bddDerivOn`): `ψ` represents an element of `W^{k,∞}(Ω)`
(`TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn`), and multiplication by `W^{k,∞}(Ω)` preserves
`W^{k,p}(Ω)` (`TauCeti.Wkp.exists_value_ae_eq_mul_top`). This is the form in which variable
coefficients act on Sobolev functions on a half-space or on the whole space, where `closure Ω` is
not compact and `TauCeti.Wkp.exists_value_ae_eq_mul_of_contDiffOn` does not apply.

Conversely, a function `ρ` of this kind bounded below by `λ > 0` can be divided out: if
`v ∈ Lᵖ(Ω)` and `ρ v ∈ W^{k,p}(Ω)`, then `v ∈ W^{k,p}(Ω)`
(`TauCeti.Wkp.exists_value_eq_of_value_ae_eq_mul`). The derivatives of `v` are found one at a
time: `ρ ∂ᵥv = ∂ᵥ(ρ v) - (∂ᵥρ) v`, so a gain of regularity for `v` passes to its derivatives.
Only `ρ⁻¹` itself, never a derivative of `ρ⁻¹` of order above one, enters the argument. This is
how an elliptic equation, solved for one second derivative of the solution, yields the regularity
of that derivative.

## Main declarations

* `TauCeti.Wkp.exists_value_ae_eq_mul_of_bddDerivOn`: multiplication by a `Cᵏ`
  function with bounded derivatives preserves `W^{k,p}(Ω)`.
* `TauCeti.Wkp.exists_value_eq_of_value_ae_eq_mul`: division by such a function bounded below by
  a positive constant preserves `W^{k,p}(Ω)`.
-/

public section

namespace TauCeti

namespace Wkp

open MeasureTheory TopologicalSpace
open scoped ContDiff

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- **Multiplication by a function with bounded derivatives in `W^{k,p}`.** Let `ψ` be `Cᵏ` on
the open set `Ω`, with every derivative of order at most `k` bounded on `Ω`. If
`u ∈ W^{k,p}(Ω)`, then `ψ u` lies in `W^{k,p}(Ω)`: some element of `W^{k,p}(Ω)` has value `ψ u`
almost everywhere on `Ω`.

Neither `Ω` nor `closure Ω` need be bounded, unlike in
`TauCeti.Wkp.exists_value_ae_eq_mul_of_contDiffOn`, where compactness of `closure Ω` bounds the
derivatives of `ψ`. -/
theorem exists_value_ae_eq_mul_of_bddDerivOn {k : ℕ} {psi : E → ℝ}
    (hpsi : BddDerivOn ℝ k psi Omega) (u : Wkp mu Omega p k) :
    ∃ w : Wkp mu Omega p k, (value k w : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => psi x * value k u x := by
  -- `ψ` represents an element of `W^{k,∞}(Ω)`, and multiplication by it preserves `W^{k,p}(Ω)`.
  obtain ⟨C, hC⟩ := hpsi.exists_bound
  obtain ⟨P, hP⟩ := exists_value_ae_eq_of_contDiffOn (mu := mu) (p := ⊤) k hpsi.contDiffOn
    fun i hi => memLp_top_of_bound
      ((ContinuousOn.continuousOn_iteratedFDeriv hpsi.contDiffOn Omega.isOpen
        (by exact_mod_cast hi)).aestronglyMeasurable Omega.isOpen.measurableSet) C
      ((ae_restrict_mem Omega.isOpen.measurableSet).mono (hC i hi))
  obtain ⟨w, hw⟩ := exists_value_ae_eq_mul_top k u P
  refine ⟨w, ?_⟩
  filter_upwards [hw, hP] with x hx hPx
  rw [hx, hPx, mul_comm]

end Wkp

end TauCeti
