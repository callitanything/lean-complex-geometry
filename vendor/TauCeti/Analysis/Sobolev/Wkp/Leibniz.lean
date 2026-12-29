/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Sobolev/Wkp/Leibniz.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Sobolev.Leibniz
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.Wkp.BoundedMultiplication
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Topology.ContinuousMap.CompactlySupported
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# The Leibniz rule for the weak gradient and the weak Hessian

Let `ζ` be a smooth function on a finite-dimensional real inner product space. This file computes
the recorded weak derivatives of any Sobolev function whose value is `ζ u`:

* if `u, w ∈ W^{1,p}(Ω)` and `w = ζ u` almost everywhere on `Ω`, then
  `∇w = ζ ∇u + u ∇ζ` (`TauCeti.Wkp.iteratedGradient_zero_ae_eq_of_value_ae_eq_mul`);
* if `u, w ∈ W^{2,p}(Ω)` and `w = ζ u` almost everywhere on `Ω`, then the weak Hessian is

  `D²w = ζ D²u + ∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ`

  (`TauCeti.Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul`), where `D²w` is
  `TauCeti.Wkp.iteratedGradient 1 w`, a field of endomorphisms of `E`, and `a ⊗ b` denotes the
  rank-one map `v ↦ ⟪a, v⟫ b`. The remainder `∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ`
  (`TauCeti.leibnizRemainder`) is at most
  `2 ‖∇ζ‖ ‖∇u‖ + ‖D²ζ‖ |u|` pointwise in operator norm (`TauCeti.norm_leibnizRemainder_le`), and it
  vanishes off the support of `ζ` (`TauCeti.leibnizRemainder_eq_zero_of_notMem_tsupport`).
* consequently `‖D²w - ζ D²u‖ ≤ 2 c₁ ‖∇u‖ + c₂ ‖u‖` for `‖∇ζ‖ ≤ c₁`, `‖D²ζ‖ ≤ c₂`
  (`TauCeti.Wkp.norm_iteratedGradient_one_sub_toLp_le_of_value_ae_eq_mul`), and for a cutoff `ζ`
  with `|ζ| ≤ 1`, `‖D²w‖ ≤ ‖D²u‖ + 2 c₁ ‖∇u‖ + c₂ ‖u‖`
  (`TauCeti.Wkp.norm_iteratedGradient_one_le_of_value_ae_eq_mul`).

Nothing is assumed about `ζ` beyond smoothness, nor about `Ω` beyond openness: the formulas follow
from uniqueness of weak derivatives, so they hold for every `w` with value `ζ u`, however it was
produced. When `ζ` has compact support in `Ω` and `p < ∞`, such a `w` exists in `W^{k,p}_0(Ω)` by
`TauCeti.Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul`.

Such a `w` also exists in `W^{k,p}(Ω)` whenever `ζ` is `Cᵏ` on a set of unique
differentiability, for instance an open set, containing the compact set `closure Ω`
(`TauCeti.Wkp.exists_value_ae_eq_mul_of_contDiffOn`), for every `1 ≤ p ≤ ∞`. The factor need
not be differentiable away from `closure Ω`: this is the form in which the derivatives of a
coefficient field of class `C^{k+1}` on a larger domain act on Sobolev functions on a compactly
contained subdomain. On an arbitrary open `Ω`, such a `w` exists in `W^{k,p}(Ω)` whenever `ζ` has
compact support (`TauCeti.Wkp.exists_value_ae_eq_mul_of_hasCompactSupport`); the support may meet
`∂Ω`, which is the situation of a cutoff near a boundary point.

The Hessian formula is what localizes a second-order estimate. Writing `L = ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼ`, it
gives `L(ζ u) = ζ L u + (terms in ∇u and u)`, so an estimate for compactly supported functions,
applied to `ζ u`, controls `ζ D²u` by `ζ L u` and lower-order norms of `u`. In that form, for `ζ`
compactly supported with `‖∇ζ‖ ≤ M₁` and `‖D²ζ‖ ≤ M₂`, the remainder is an element `T` of `Lᵖ`
vanishing off the support of `ζ` with `‖T‖ ≤ 2 M₁ ‖∇u‖ + M₂ ‖u‖`, and `‖ζ D²u‖ = ‖D²w - T‖`
(`TauCeti.Wkp.exists_iteratedGradient_one_ae_eq_smul_add_of_value_ae_eq_mul`). For `U ⊆ Ω` open
of finite measure, `ζ` compactly supported in `U` and `q ≤ p` finite, the product `ζ u` lies in
`W^{2,q}_0(U)` with weak Hessian `ζ D²u + T`
(`TauCeti.Wkp.exists_mem_wkp0Submodule_iteratedGradient_ae_eq`), and the remainder lies in `Lᵖ(U)`
with `‖T‖ ≤ 2 M₁ ‖∇u‖ + M₂ ‖u‖` (`TauCeti.Wkp.memLp_leibnizRemainder_and_lpNorm_le`). For `ζ`
compactly supported in a set `K ⊆ Ω` and `p < ∞`, the product `ζ u`, extended by zero, lies in
`W^{2,p}(E)` with value `1_K ζ u` and weak Hessian `1_Ω (ζ D²u + T)`
(`TauCeti.Wkp.exists_value_ae_eq_indicator_mul`).

## References

* L. C. Evans, *Partial Differential Equations*, §5.2.3, Theorem 1(iv).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  proof of Theorem 9.11.
-/

public section

namespace TauCeti

open scoped Gradient

section LeibnizRemainder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

end LeibnizRemainder

namespace Wkp

open MeasureTheory TopologicalSpace
open scoped Gradient ContDiff

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {zeta : E → ℝ}

/-- **Multiplication by a `Cᵏ` function in `W^{k,p}`.** Let `Ω` have compact closure inside a set
`U` of unique differentiability, for instance an open set. If `ψ` is `Cᵏ` on `U` and
`u ∈ W^{k,p}(Ω)`, then `ψ u` lies in `W^{k,p}(Ω)`: some element of `W^{k,p}(Ω)` has value `ψ u`
almost everywhere on `Ω`.

The hypothesis asks for as many derivatives of `ψ` as the Sobolev order. No bound on `ψ` or its
derivatives is assumed: they are bounded on the compact set `closure Ω`, so this is a case of
`TauCeti.Wkp.exists_value_ae_eq_mul_of_bddDerivOn`. The set `U` need not be open, so `ψ` may be
`Cᵏ` only up to the boundary of `Ω`, as for the chart reading of a smooth function on a manifold
with boundary. On `Ω` the derivative of `ψ` within `U` is its derivative. -/
theorem exists_value_ae_eq_mul_of_contDiffOn {U : Set E} (hU : UniqueDiffOn ℝ U)
    (hΩ : IsCompact (closure (Omega : Set E))) (hΩU : closure (Omega : Set E) ⊆ U) (k : ℕ)
    {psi : E → ℝ} (hpsi : ContDiffOn ℝ k psi U) (u : Wkp mu Omega p k) :
    ∃ w : Wkp mu Omega p k, (value k w : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => psi x * value k u x :=
  exists_value_ae_eq_mul_of_bddDerivOn
    (hpsi.bddDerivOn_of_isCompact_closure hU Omega.isOpen hΩ hΩU) u

/-- **Multiplication by a compactly supported smooth function in `W^{k,p}`.** If `ψ` is smooth with
compact support and `u ∈ W^{k,p}(Ω)`, then `ψ u` lies in `W^{k,p}(Ω)`: some element of
`W^{k,p}(Ω)` has value `ψ u` almost everywhere on `Ω`. The open set `Ω` is arbitrary, and the
support of `ψ` may meet `∂Ω`. -/
theorem exists_value_ae_eq_mul_of_hasCompactSupport (k : ℕ) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ∞ psi) (hcpt : HasCompactSupport psi) (u : Wkp mu Omega p k) :
    ∃ w : Wkp mu Omega p k, (value k w : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => psi x * value k u x := by
  -- Multiply on the bounded set `Ω ∩ B(0, r)` containing `Ω ∩ tsupport ψ`, then extend by zero.
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).1 hcpt.isCompact.isBounded
  set Omega' : Opens E := Omega ⊓ ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hsub : Omega' ≤ Omega := inf_le_left
  have hcl : closure (Omega' : Set E) ⊆ Metric.closedBall 0 r :=
    closure_minimal (fun x hx => Metric.ball_subset_closedBall hx.2) Metric.isClosed_closedBall
  obtain ⟨w', hw'⟩ := exists_value_ae_eq_mul_of_contDiffOn uniqueDiffOn_univ
    ((isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure hcl) (Set.subset_univ _) k
    (hpsi.contDiffOn.of_le (by simp)) (restrictL hsub k u)
  obtain ⟨w, hw⟩ := exists_value_ae_eq_indicator_of_isClosed (V := Omega) (isClosed_tsupport psi)
    (fun x hx => Opens.mem_inf.2 ⟨hx.1, hr hx.2⟩) k w' (by
      filter_upwards [hw'] with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul])
  have hm : MeasurableSet (Omega' : Set E) := Omega'.isOpen.measurableSet
  refine ⟨w, ?_⟩
  filter_upwards [hw, ae_restrict_of_ae ((ae_restrict_iff' hm).1 hw'),
    ae_restrict_of_ae ((ae_restrict_iff' hm).1 (value_restrictL_ae hsub k u)),
    ae_restrict_mem Omega.isOpen.measurableSet] with x h₁ h₂ h₃ hxΩ
  rw [h₁]
  by_cases hx : x ∈ (Omega' : Set E)
  · rw [Set.indicator_of_mem hx, h₂ hx, h₃ hx]
  · have hxψ : x ∉ tsupport psi := fun h => hx (Opens.mem_inf.2 ⟨hxΩ, hr h⟩)
    rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hxψ, zero_mul]

end Wkp

end TauCeti
