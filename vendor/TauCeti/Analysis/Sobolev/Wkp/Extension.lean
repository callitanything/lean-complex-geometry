/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/Wkp/Extension.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Sobolev.CompactSupport
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.MeasureTheory.Measure.Restrict
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Sobolev.Leibniz

/-!
# Zero extension of arbitrary-order Sobolev functions with zero boundary values

Extension by zero from an open set `Ω` to a larger open set `Ω'` is a linear isometry
`W^{k,p}_0(Ω) → W^{k,p}_0(Ω')` for every natural order and `1 ≤ p ≤ ∞`. Its value and
highest weak derivative are the zero extensions of the corresponding `Lᵖ` fields.
Restriction back to `Ω` recovers the original Sobolev function, and extensions compose.
No boundary regularity or boundedness is required.

This transport lets whole-space approximation and derivative estimates apply to
zero-boundary functions on a domain. The zero-boundary condition is essential: a general
domain Sobolev function can acquire singular distributional derivatives across the boundary.

The extension is characterized by continuity and its action on the dense family of test
functions: a test function on `Ω` becomes the same function on `Ω'`.

Without the zero-boundary condition, a function still extends by zero when it vanishes near the
part of `∂Ω` that the extension crosses: if `u ∈ W^{k,p}(Ω)` vanishes almost everywhere off a
closed set `K` with `V ∩ K ⊆ Ω`, then its extension by zero lies in `W^{k,p}(V)`
(`TauCeti.Wkp.exists_value_ae_eq_indicator_of_isClosed`), which still vanishes off `K`
(`TauCeti.Wkp.value_ae_eq_zero_of_value_ae_eq_indicator`) and whose highest weak derivative is the
extension by zero of that of `u` (`TauCeti.Wkp.iteratedGradient_ae_eq_indicator_of_isClosed`).
Here `Ω` need not lie in `V`, and `K`
may meet `∂Ω` outside `V`. This is how a function on a domain, cut off near a boundary point,
becomes a function on the model half-space of a boundary chart. When `Ω ∩ U = V ∩ U` for an open
`U ⊇ K` and the first-order part of `u ∈ W^{2,p}(Ω)` has zero boundary values, the first-order part
of the extension has zero boundary values on `V` too
(`TauCeti.Wkp.exists_value_ae_eq_indicator_of_inter_eq_of_isCompact`).

## References

L. C. Evans, *Partial Differential Equations*, §5.5; H. Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations*, Lemma 9.5.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega Omega' Omega'' : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-! ### Extension by zero across an artificial boundary -/

/-- **Extension by zero across an artificial boundary.** Let `u ∈ W^{k,p}(Ω)` vanish almost
everywhere on `Ω` off a closed set `K`, and let `V` be open with `V ∩ K ⊆ Ω`. Then the extension of
`u` by zero, restricted to `V`, is the value of an element of `W^{k,p}(V)`. The set `Ω` need not lie
in `V`, and no boundary condition is imposed on the part of `∂Ω` outside `V`. -/
theorem Wkp.exists_value_ae_eq_indicator_of_isClosed {V : Opens E} {K : Set E} (hK : IsClosed K)
    (hKV : (V : Set E) ∩ K ⊆ Omega) :
    ∀ (k : ℕ) (u : Wkp mu Omega p k), (∀ᵐ x ∂mu.restrict Omega, x ∉ K → Wkp.value k u x = 0) →
      ∃ w : Wkp mu V p k,
        Wkp.value k w =ᵐ[mu.restrict V] (Omega : Set E).indicator (Wkp.value k u) := by
  have hΩ : MeasurableSet (Omega : Set E) := Omega.isOpen.measurableSet
  -- The extension by zero of an element of `Lᵖ(Ω)` lies in `Lᵖ(V)`.
  have hLp : ∀ g : Lp ℝ p (mu.restrict Omega),
      MemLp ((Omega : Set E).indicator g) p (mu.restrict V) := fun g =>
    ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 (Lp.memLp g)).restrict _
  intro k
  induction k with
  | zero => exact fun u _ => ⟨(hLp (Wkp.value 0 u)).toLp _, by
      rw [Wkp.value_zero]
      exact (hLp _).coeFn_toLp⟩
  | succ k ih =>
    intro u hu
    refine (Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn (stdOrthonormalBasis ℝ E)
      ((hLp (Wkp.value (k + 1) u)).toLp _) k fun i => ?_).imp
        fun w (hw : Wkp.value (k + 1) w = _) => hw ▸
        (hLp (Wkp.value (k + 1) u)).coeFn_toLp
    -- A directional derivative `d` of `u` vanishes off `K`, so it extends by induction.
    obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value k u (stdOrthonormalBasis ℝ E i)
    have hd0 : ∀ᵐ x ∂mu.restrict Omega, x ∉ K → Wkp.value k d x = 0 :=
      hd.ae_eq_zero_of_isOpen hK.isOpen_compl hu
    obtain ⟨w, hw⟩ := ih d hd0
    exact ⟨w, ((hd.indicator_of_isClosed hK hKV hu hd0).congr_ae
      (hLp (Wkp.value (k + 1) u)).coeFn_toLp.symm).congr_ae_deriv hw.symm⟩

end TauCeti
