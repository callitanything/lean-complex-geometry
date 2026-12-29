/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Distribution/WaveFrontSet/EllipticRegularity.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.LineDeriv
public import TauCeti.Analysis.Distribution.WaveFrontSet.SingularSupport
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Microlocal elliptic regularity for differential operators

Let `P = ∑ i ∈ s, c i a i ∂^(m i)` be a linear differential operator with smooth real coefficient
functions `a i`, complex constants `c i` and iterated directional derivatives `∂^(m i)` of orders
`k i ≤ M`; writing a smooth complex coefficient as `u + i v`, this covers every operator with
smooth complex coefficients. Its principal symbol of order `M` at `x`, in the geometric convention
without factors of `i`, is the homogeneous polynomial

`σ_M(P)(x, ξ) = ∑ i ∈ s with k i = M, c i a i(x) ∏ₗ ⟪m i l, ξ⟫`,

that is, `TauCeti.principalSymbol`: `TauCeti.constCoeffPrincipalSymbol` of the coefficients
`c i a i(x)` frozen at `x`. Its *characteristic set* `Char(P)` (`TauCeti.characteristicSet`)
consists of the points `(x, ξ)` with `ξ ≠ 0` and `σ_M(P)(x, ξ) = 0`; for constant coefficients
this is `TauCeti.constCoeffCharacteristicSet`. This file proves
**microlocal elliptic regularity**: at a noncharacteristic covector, `T` is as regular as `P T`,

`WF(T) ⊆ WF(P T) ∪ Char(P)`

(`Distribution.waveFrontSet_subset_waveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_union`).
Together with the reverse microlocality `WF(P T) ⊆ WF(T)` of differential operators
(`Distribution.waveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_subset`), an operator
elliptic at every point of `Ω` satisfies `WF(P T) = WF(T)`, and hence has the same singular
support: `P T` is smooth on an open set exactly when `T` is. In particular such an operator is
hypoelliptic, and every distributional solution of `P T = 0` is a function smooth on `Ω`. The
constant-coefficient statements are the special case `a i = 1`, and the Laplacian is the basic
example (`Distribution.waveFrontSet_laplacianCLM`), for which this is Weyl's lemma.

The same holds for square systems `(P T) j = ∑ i, ∑ a ∈ s, c i j a g i j a ∂^(m a) (T i)` acting
on finitely many distributions `T i`: if the matrix of the principal symbols of the entries is
invertible at `(x, ξ)` and every `(P T) j` is microlocally smooth there, so is every `T i`
(`Distribution.IsMicrolocallySmoothAt.of_sum_sum_smul_smulLeftCLM_iteratedLineDerivOp`). This is
the form needed for operators between vector bundles, which are systems in local frames.
Ellipticity of a system is invertibility of its principal symbol matrix, not nonvanishing of its
entries, so the scalar statement cannot be applied entry by entry; the scalar statement is the
system with one component.

## The argument

Write `L(T, ψ)(η) = T (ψ e_η)` for the localized Fourier transform, and
`p(y, η) = ∑ a ∈ s, c a g a(y) ∏ₗ 2πi ⟪m a l, η⟫` for the full symbol of a scalar operator in the
frequency variable of Mathlib's Fourier transform. Moving the derivatives onto the cutoff,
`L(∂_v T, ψ) = 2πi ⟪v, η⟫ L(T, ψ) - L(T, ∂_v ψ)` and `L(g T, ψ) = L(T, g ψ)`, gives

`L(T, p(·, η) Ψ)(η) = L(P T, Ψ)(η) - ∑ a ∈ s, c a D_a(η)`,

where each error `D_a` only involves `L(T, ∂^β (g a Ψ))` for derivatives of `g a Ψ`, with one
power of `η` less than `p`. For a system, let `A(y, η)` be the matrix of the terms of order `M`
of the full symbols of the entries, `(2πi) ^ M` times the principal symbol matrix. Near a
noncharacteristic `(x, ξ)`, `|det A(y, η)| ≥ c (1 + ‖η‖) ^ (M r)`, with `r` the number of
components, for `y` near `x` and `η` in an open cone `Γ` around `ξ` outside a ball: the
determinant of the principal symbol matrix is homogeneous of degree `M r`
(`TauCeti.exists_nhds_cone_le_norm_of_continuous_of_homogeneous`). To estimate `L(T q, φ)(η)`
for a cutoff `φ`, apply the identity to the frequency-dependent cutoffs `Ψ j = (A⁻¹) j q φ`
(Hörmander I, proof of Theorem 8.3.1), obtained by multiplying `φ` by an entry of the adjugate of
`A` and dividing by its determinant, so that `∑ j, A i j Ψ j = δ_iq φ`
(`TestFunction.exists_sum_mul_eq_ite_of_forall_det_ne_zero`). Their derivatives are
`O((1 + ‖η‖) ^ (-M))`, and the terms of order less than `M` of the full symbols become errors one
power of `η` smaller. Since the cutoffs depend on `η`, every estimate is made uniform over the
cutoffs supported in a fixed compact set with bounded derivatives of some order: the polynomial
growth of the localized Fourier transform (`Distribution.exists_forall_norm_localFourier_le`) and
the rapid decay of `L((P T) j, Ψ)` on `Γ`
(`IsMicrolocallySmoothAt.exists_nhds_cone_forall_one_add_norm_pow_mul_norm_localFourier_le`, on one
cone for all `j` by `exists_nhds_cone_forall_forall_one_add_norm_pow_mul_norm_localFourier_le`).
If every `L(T i, φ)` is `O(B (1 + ‖η‖) ^ (k - d))` on `Γ` for the cutoffs `φ` whose derivatives
are bounded by `B`, the identity shows that it is `O(B (1 + ‖η‖) ^ (k - d - 1))`, and induction on
`d` gives rapid decay on `Γ`.

## Main definitions

* `TauCeti.constCoeffPrincipalSymbol s c m M`: the principal symbol `σ_M(P)` of order `M` of a
  constant-coefficient operator.
* `TauCeti.constCoeffCharacteristicSet s c m M`: its characteristic set `Char(P)`.
* `TauCeti.principalSymbol s b m M x`: the principal symbol of `P = ∑ i ∈ s, b i ∂^(m i)` with the
  coefficient functions `b i` frozen at `x`.
* `TauCeti.characteristicSet s b m M`: its characteristic set `Char(P)`.

## Main results

* `TauCeti.eventually_forall_constCoeffPrincipalSymbol_ne_zero`: for coefficients depending
  continuously on a point, ellipticity at a point holds at all nearby points.
* `TauCeti.constCoeffPrincipalSymbol_laplacian`: the principal symbol of the Laplacian is
  `‖ξ‖ ^ 2`.
* `TauCeti.exists_nhds_cone_le_norm_principalSymbol`: a principal symbol with
  continuous coefficients that does not vanish at `(x, ξ)` is bounded below by `c₀ ‖η‖ ^ M` for
  `y` near `x` and `η` in an open cone around `ξ`.
* `TauCeti.exists_mul_one_add_norm_pow_le_norm_sum_mul_prod`: on such a cone the full symbol
  `∑ i ∈ s, b i y ∏ₗ 2πi ⟪m i l, η⟫`, lower-order terms included, is bounded below by a multiple
  of `(1 + ‖η‖) ^ M` outside a ball.
* `Distribution.IsMicrolocallySmoothAt.of_sum_sum_smul_smulLeftCLM_iteratedLineDerivOp` and
  its wave front set form
  `waveFrontSet_subset_iUnion_waveFrontSet_sum_sum_smul_smulLeftCLM_iteratedLineDerivOp_union`:
  microlocal elliptic regularity for square systems with invertible principal symbol matrix.
* `Distribution.IsMicrolocallySmoothAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp`: if `P T` is
  microlocally smooth at `(x, ξ)` and `σ_M(P)(x, ξ) ≠ 0`, then `T` is microlocally smooth there.
* `Distribution.waveFrontSet_subset_waveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_union`:
  `WF(T) ⊆ WF(P T) ∪ Char(P)`.
* `Distribution.waveFrontSet_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero`,
  `Distribution.singularSupport_sum_smul_smulLeftCLM_iteratedLineDerivOp_of_forall_ne_zero`: an
  elliptic operator preserves the wave front set and the singular support.
* `Distribution.IsMicrolocallySmoothAt.of_sum_smul_iteratedLineDerivOp`,
  `Distribution.waveFrontSet_subset_waveFrontSet_sum_smul_iteratedLineDerivOp_union`,
  `Distribution.waveFrontSet_sum_smul_iteratedLineDerivOp_of_forall_ne_zero`,
  `Distribution.singularSupport_sum_smul_iteratedLineDerivOp_of_forall_ne_zero`: the same for
  constant coefficients.
* `Distribution.waveFrontSet_laplacianCLM`, `Distribution.singularSupport_laplacianCLM`:
  `WF(Δ T) = WF(T)` and `singsupp(Δ T) = singsupp(T)` for the Laplacian
  `Δ = LineDeriv.laplacianCLM ℝ E 𝓓'(Ω, ℂ)`.
* `Distribution.exists_contDiffOn_eq_ofFun_of_sum_smul_smulLeftCLM_iteratedLineDerivOp_eq_ofFun`:
  elliptic operators are hypoelliptic: if `P T` is a function smooth on `Ω`, so is `T`.
* `Distribution.exists_contDiffOn_eq_ofFun_of_sum_smul_smulLeftCLM_iteratedLineDerivOp_eq_zero`,
  `Distribution.exists_contDiffOn_eq_ofFun_of_sum_smul_iteratedLineDerivOp_eq_zero`: every
  distributional solution of `P T = 0` is a smooth function.
* `Distribution.exists_contDiffOn_eq_ofFun_of_laplacianCLM_eq_zero`: Weyl's lemma for
  distributions, `Δ T = 0` makes `T` a smooth function.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.3.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, Lecture I, §7.
-/

public section

noncomputable section

open Complex Filter LineDeriv Real Set TopologicalSpace TestFunction
open scoped Distributions Topology RealInnerProductSpace ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The principal symbol and the characteristic set -/

/-- The **principal symbol** of order `M` of the constant-coefficient operator
`P = ∑ i ∈ s, c i ∂^(m i)`, in the geometric convention without factors of `i`:
`σ_M(P)(ξ) = ∑ i ∈ s with k i = M, c i ∏ₗ ⟪m i l, ξ⟫`. Only the terms of order exactly `M`
contribute. -/
def constCoeffPrincipalSymbol {ι : Type*} (s : Finset ι) (c : ι → ℂ) {k : ι → ℕ}
    (m : ∀ i, Fin (k i) → E) (M : ℕ) (ξ : E) : ℂ :=
  ∑ i ∈ s with k i = M, c i * ∏ l, (⟪m i l, ξ⟫ : ℂ)

theorem constCoeffPrincipalSymbol_def {ι : Type*} (s : Finset ι) (c : ι → ℂ) {k : ι → ℕ}
    (m : ∀ i, Fin (k i) → E) (M : ℕ) (ξ : E) :
    constCoeffPrincipalSymbol s c m M ξ = ∑ i ∈ s with k i = M, c i * ∏ l, (⟪m i l, ξ⟫ : ℂ) :=
  (rfl)

/-- The **principal symbol** of order `M` at `x` of the operator `P = ∑ i ∈ s, b i ∂^(m i)` with
coefficient functions `b i`: the principal symbol of the constant-coefficient operator with the
coefficients frozen at `x`, `σ_M(P)(x, ξ) = ∑ i ∈ s with k i = M, b i x ∏ₗ ⟪m i l, ξ⟫`. -/
def principalSymbol {ι : Type*} (s : Finset ι) (b : ι → E → ℂ) {k : ι → ℕ}
    (m : ∀ i, Fin (k i) → E) (M : ℕ) (x ξ : E) : ℂ :=
  constCoeffPrincipalSymbol s (fun i ↦ b i x) m M ξ

theorem principalSymbol_def {ι : Type*} (s : Finset ι) (b : ι → E → ℂ) {k : ι → ℕ}
    (m : ∀ i, Fin (k i) → E) (M : ℕ) (x ξ : E) :
    principalSymbol s b m M x ξ = constCoeffPrincipalSymbol s (fun i ↦ b i x) m M ξ :=
  (rfl)

end TauCeti

namespace Distribution

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

/-! ### Polynomial bounds for the symbol -/

/-! ### Transfer of decay through derivatives -/

/-! ### The regularity induction -/

/-! ### Microlocal elliptic regularity -/

variable [FiniteDimensional ℝ E]

/-! ### Smoothness of solutions -/

end Distribution
