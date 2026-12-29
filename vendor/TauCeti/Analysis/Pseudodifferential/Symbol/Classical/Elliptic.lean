/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Symbol/Classical/Elliptic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Comp
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Map
public import TauCeti.Analysis.Pseudodifferential.Symbol.Elliptic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
public import TauCeti.Analysis.Normed.Operator.Banach
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Ellipticity of classical symbols at large frequencies

A classical symbol is elliptic when its principal symbol is invertible at every nonzero
frequency. Its inverse principal symbol is homogeneous of degree `-m` and is determined uniquely
by the two inverse identities.

The principal symbol `a_m` of a classical symbol `a` of order `m` governs the full symbol at large
frequencies: `a(x, ξ) - a_m(x, ξ)` has order `m - 1`. This file reads invertibility of `a_m` off
invertibility of the full symbol with the inverse bound `‖a(x, ξ)⁻¹‖ ≤ C ⟨ξ⟩^(-m)`
(`TauCeti.Symbol.IsEllipticOn`), and conversely, both globally and microlocally.

* `TauCeti.ClassicalSymbol.isElliptic_iff_forall_isCompact`: `a` is elliptic, that is `a_m(x, ξ)`
  is invertible at every nonzero frequency, exactly when on every compact set of positions the full
  symbol is invertible with the inverse bound at all large frequencies.
* `TauCeti.ClassicalSymbol.exists_isEllipticOn_of_isInvertible_coefficient_principal`: **microlocal
  ellipticity.** If `a_m(x₀, ξ₀)` is invertible at one point with `ξ₀ ≠ 0`, then the full symbol is
  invertible with the inverse bound at the points `(x, ξ)` with `x` near `x₀`, `ξ` in an open cone
  around `ξ₀` and `‖ξ‖` large. Since `a_m` is continuous away from `ξ = 0` and homogeneous, it is
  invertible with `‖a_m(x, ξ)⁻¹‖ ≤ B ‖ξ‖^(-m)` on such a conic neighbourhood
  (`TauCeti.HomogeneousSymbol.exists_isInvertible_and_norm_inverse_le_rpow`), and the full symbol
  is a small perturbation of it there.
* `TauCeti.ClassicalSymbol.isInvertible_coefficient_principal_of_isEllipticOn`: the converse,
  along the ray through `ξ₀`
  (`TauCeti.ClassicalSymbol.isInvertible_coefficient_principal_of_eventually`).

Together these say that the characteristic set of a classical symbol is the set of nonzero
covectors at which its principal symbol is not invertible
(`TauCeti.ClassicalSymbol.mem_characteristicSet_toSymbol_iff`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1 (classical
  symbols, their principal symbols and the characteristic set).
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (4.1)–(4.6).
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

namespace ClassicalSymbol

open HomogeneousSymbol

section

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-! ### Elliptic classical symbols -/

section Elliptic

variable [CompleteSpace V]

/-- **Invertibility at large frequencies from the principal symbol.** Let `K` be a compact set of
positions and `Γ` a set of frequencies such that the principal symbol `a_m(x, ξ)` of a classical
symbol of order `m` is invertible for `x ∈ K`, `ξ ∈ Γ` and `‖ξ‖ ≥ 2`, with
`‖a_m(x, ξ)⁻¹‖ ≤ C₀ ⟨ξ⟩^(-m)`. Then the full symbol `a(x, ξ)` is invertible for `x ∈ K` and `ξ ∈ Γ`
of norm at least some radius `R`, with `‖a(x, ξ)⁻¹‖ ≤ C ⟨ξ⟩^(-m)`. Nothing is assumed at positions
outside `K` or at frequencies outside `Γ`. -/
theorem exists_isInvertible_and_norm_inverse_le_of_principal {a : ClassicalSymbol n V W m}
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) {Γ : Set (CoordinateSpace n)} {C₀ : ℝ}
    (h : ∀ x ∈ K, ∀ ξ ∈ Γ, 2 ≤ ‖ξ‖ → (a.principal.coefficient (x, ξ)).IsInvertible ∧
      ‖(a.principal.coefficient (x, ξ)).inverse‖ ≤ C₀ * (1 + ‖ξ‖ ^ 2) ^ (-m / 2)) :
    ∃ R C : ℝ, ∀ x ∈ K, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → (a.toSymbol.coefficient (x, ξ)).IsInvertible ∧
      ‖(a.toSymbol.coefficient (x, ξ)).inverse‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-m / 2) := by
  obtain ⟨C₁, hC₁⟩ := a.exists_norm_toSymbol_sub_principal_le hK
  refine ⟨max 2 (2 * C₀ * C₁), 2 * C₀, fun x hx ξ hξΓ hξ ↦ ?_⟩
  have h2 : 2 ≤ ‖ξ‖ := (le_max_left _ _).trans hξ
  exact (h x hx ξ hξΓ h2).1.isInvertible_and_norm_inverse_le_of_norm_sub_le_rpow_weight
    (by positivity) (le_max_right _ _) hξ (h x hx ξ hξΓ h2).2 (hC₁ x hx ξ h2)

end Elliptic

section PointwiseAdjoint

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

variable (a : ClassicalSymbol n V W m)

end PointwiseAdjoint

end

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-! ### Global ellipticity -/

/-! ### Microlocal ellipticity -/

end ClassicalSymbol

end TauCeti
