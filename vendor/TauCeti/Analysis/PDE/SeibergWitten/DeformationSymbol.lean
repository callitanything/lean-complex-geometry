/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/PDE/SeibergWitten/DeformationSymbol.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Square
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.Complex.Orientation

/-!
# The principal symbol of the anti-self-dual deformation operator

On an oriented Riemannian four-manifold the gauge-fixed linearization of the anti-self-dual
equations is the first-order operator `δ₀ = (-d*, √2 d⁺) : Ω¹ → Ω⁰ ⊕ Ω⁺`. Its principal symbol at
a covector `ξ` is the linear map
`σ_ξ(a) = (⟪ξ, a⟫, √2 (ξ ∧ a)⁺)`, `(ξ ∧ a)⁺ = (ξ ∧ a + ⋆(ξ ∧ a)) / 2`,
from covectors to `ℝ ⊕ Λ⁺` (`TauCeti.SeibergWitten.deformationSymbol`, and restricted to the
self-dual submodule `Λ⁺`, `TauCeti.SeibergWitten.deformationSymbolSelfDual`); here a covector is
identified with a vector, and a two-form with a two-vector, through the metric. This file
proves the pointwise algebra of `σ_ξ` used to orient the determinant line of `δ₀`.

**Ellipticity.** `⟪ξ, a⟫ ⟪ξ, b⟫ + ⟪√2 (ξ ∧ a)⁺, √2 (ξ ∧ b)⁺⟫ = ‖ξ‖² ⟪a, b⟫`, so for `ξ ≠ 0` the
symbol is `‖ξ‖` times an isometry into `ℝ ⊕ Λ⁺` with the Euclidean inner product (using only that
`(ξ ∧ a) ∧ (ξ ∧ b)` repeats `ξ`). Since `dim V = 4` and `dim Λ⁺ = 3`, `σ_ξ` is a linear isomorphism
`V ≃ₗ[ℝ] ℝ × Λ⁺` at every nonzero covector (`TauCeti.SeibergWitten.deformationSymbolEquiv`).
Moreover `σ_ξ` is natural under orientation-preserving linear isometries
(`TauCeti.SeibergWitten.deformationSymbol_map`).

**Complex linearity.** Let `J` be an orthogonal almost complex structure inducing the
orientation, with Kähler two-vector `ω` (`TauCeti.AlmostComplexStructure.kahlerForm`) and
`ω_u = ω / √2`, a unit self-dual form. On `ℝ ⊕ Λ⁺ = ℝ ⊕ ℝ ω_u ⊕ (ℝ ω_u)ᗮ` put
`J′(f, g ω_u + ρ) = (-g, f ω_u + ω_u × ρ)`, where `ω_u × ρ = D_J ρ / 2` is the rotation by a right
angle of the anti-`J`-invariant self-dual forms, `D_J` being the derivation action of `J` on
two-forms. As a formula on `ℝ ⊕ ⋀²`, `J′(f, η) = (-⟪ω_u, η⟫, f ω_u + D_J η / 2)`
(`TauCeti.SeibergWitten.deformationComplexStructure`). Then `J′` preserves `ℝ ⊕ Λ⁺`, is orthogonal
and squares to `-1` there (`TauCeti.SeibergWitten.deformationSelfDualComplexStructure`), and
`σ_ξ (J a) = J′ (σ_ξ a)` for every `ξ`
(`TauCeti.SeibergWitten.isComplexLinearMap_deformationSymbolSelfDual`). Consequently
the complex-linear part `δ_ω = (δ₀ - J′ δ₀ J) / 2` of `δ₀` has the same principal symbol as `δ₀`:
their difference is of order zero.

**The frame calculation.** Let `e` be a positively oriented orthonormal basis with `J e₀ = e₁` and
`J e₂ = e₃`, and put `ρ₁ = (√2 / 2) (e₀ ∧ e₂ - e₁ ∧ e₃)` and `ρ₂ = (√2 / 2) (e₀ ∧ e₃ + e₁ ∧ e₂)`.
At `ξ = e₀` the symbol sends the frame `(e₀, e₁, e₂, e₃)` to `((1, 0), (0, ω_u), (0, ρ₁), (0, ρ₂))`,
an orthonormal frame of `ℝ ⊕ Λ⁺`, and `J′ (1, 0) = (0, ω_u)`, `J′ (0, ρ₁) = (0, ρ₂)`. So the
symbol carries the `J`-adapted real orthonormal basis `(e₀, J e₀, e₂, J e₂)` of `V` (with complex
basis `(e₀, e₂)`) to the `J′`-adapted real orthonormal basis
`((1, 0), J′ (1, 0), (0, ρ₁), J′ (0, ρ₁))` of `ℝ ⊕ Λ⁺` (with complex basis `((1, 0), (0, ρ₁))`).
Every unit covector is `e₀` for such a frame
(`TauCeti.AlmostComplexStructure.exists_orthonormalBasis_apply_zero_eq`), so by unitary covariance
the calculation holds at every unit `ξ`. The factor `√2` is forced: rescaling the two-form
component of `σ_ξ` by `t` gives a map intertwining `J` and `J′` only for `t = 1`
(`TauCeti.SeibergWitten.forall_deformationSymbol_toLinearMap_smul_snd_iff`), so the symbol of
`(-d*, d⁺)` is not complex linear.

**The complex orientation of `ℝ ⊕ Λ⁺`.** Since `σ_ξ` is complex linear from `J` to `J′`, it carries
the complex orientation of `J`, which is `o`, to the complex orientation of `J′`
(`TauCeti.SeibergWitten.orientation_deformationSelfDualComplexStructure`). The symbol does not
involve `J`, so the complex orientation of `J′` on `ℝ ⊕ Λ⁺` depends only on `o`, not on the choice
of `J` (`TauCeti.SeibergWitten.orientation_deformationSelfDualComplexStructure_congr`), and the
orientation `σ_ξ` carries `o` to does not depend on the nonzero covector `ξ`
(`TauCeti.SeibergWitten.map_deformationSymbolEquiv_eq_map_deformationSymbolEquiv`). This is the
pointwise model for orienting the determinant line of the complex-linear operator `δ_ω` complexly:
the complex orientations of its source and target are those the symbol of `δ₀` relates.

## Main definitions

* `TauCeti.SeibergWitten.deformationSymbol o hkl ξ`: the principal symbol `σ_ξ` of
  `δ₀ = (-d*, √2 d⁺)`, a linear map `V → ℝ × ⋀² V`.
* `Orientation.abelianDeformationSymbol`: the principal symbol of `(-2 d*, d⁺)`, with the
  two-form component viewed in the ambient exterior square.
* `TauCeti.SeibergWitten.deformationSymbolSelfDual o hkl ξ` and
  `TauCeti.SeibergWitten.deformationSymbolEquiv o hkl hξ`: `σ_ξ` valued in `ℝ × Λ⁺`, and as a
  linear isomorphism `V ≃ₗ[ℝ] ℝ × Λ⁺` for `ξ ≠ 0`.
* `TauCeti.SeibergWitten.deformationComplexStructure J` and
  `TauCeti.SeibergWitten.deformationSelfDualComplexStructure hkl he h₀ h₂`: the ambient linear
  endomorphism `J′` on `ℝ × ⋀² V` and its restriction to `ℝ × Λ⁺` bundled as an
  `AlmostComplexStructure`.

## Main results

* `TauCeti.SeibergWitten.hodgeStar_deformationSymbol_snd`: `σ_ξ` takes values in `ℝ ⊕ Λ⁺`.
* `TauCeti.SeibergWitten.deformationSymbol_fst_mul_add_inner_snd`: the polarized ellipticity
  identity `⟪ξ, a⟫ ⟪ξ, b⟫ + ⟪√2 (ξ ∧ a)⁺, √2 (ξ ∧ b)⁺⟫ = ‖ξ‖² ⟪a, b⟫`.
* `TauCeti.SeibergWitten.deformationSymbol_fst_sq_add_norm_snd_sq`,
  `TauCeti.SeibergWitten.deformationSymbol_injective`, and
  `TauCeti.SeibergWitten.deformationSymbolSelfDual_bijective`: ellipticity and bijectivity onto
  `ℝ × Λ⁺` for `ξ ≠ 0`.
* `Orientation.abelianDeformationSymbol_injective`: the abelian symbol into `ℝ × ⋀² V`
  is injective at nonzero covectors.
* `TauCeti.SeibergWitten.deformationSymbol_map` and
  `TauCeti.SeibergWitten.deformationComplexStructure_map`: covariance under orientation-preserving
  (and complex-linear) isometries.
* `TauCeti.SeibergWitten.hodgeStar_deformationComplexStructure_snd`,
  `TauCeti.SeibergWitten.deformationComplexStructure_deformationComplexStructure`, and
  `TauCeti.SeibergWitten.inner_deformationComplexStructure`: `J′` preserves `ℝ ⊕ Λ⁺`, squares to
  `-1` there, and preserves the product inner product.
* `TauCeti.SeibergWitten.deformationSymbol_comp_toLinearMap` and
  `TauCeti.SeibergWitten.isComplexLinearMap_deformationSymbolSelfDual`: `σ_ξ ∘ J = J′ ∘ σ_ξ`.
* `TauCeti.SeibergWitten.two_inv_smul_sub_deformationComplexStructure_deformationSymbol`: the
  complex-linear part of the symbol is the symbol, `(σ_ξ a - J′ (σ_ξ (J a))) / 2 = σ_ξ a`.
* `TauCeti.SeibergWitten.deformationSymbol_toLinearMap_self`,
  `TauCeti.SeibergWitten.deformationSymbol_apply_two`,
  `TauCeti.SeibergWitten.deformationSymbol_apply_three`: the frame calculation
  `J e₀ ↦ (0, ω_u)`, `e₂ ↦ (0, ρ₁)`, `e₃ ↦ (0, ρ₂)` at `ξ = e₀`.
* `TauCeti.SeibergWitten.deformationComplexStructure_one_zero`,
  `TauCeti.SeibergWitten.deformationComplexStructure_zero_smul_sub`: `J′ 1 = ω_u` and `J′ ρ₁ = ρ₂`.
* `TauCeti.SeibergWitten.deformationComplexStructure_inner_kahlerForm_of_lieMap_eq_zero`: `J′` on
  the values `(⟪ω, γ⟫, √2 β⁺)` of `δ₀` at a point where `D_J (2 β + D_J γ) = 0`, the pointwise
  input for the complex linearity of `δ₀` on a Kähler surface.
* `TauCeti.SeibergWitten.forall_deformationSymbol_toLinearMap_smul_snd_iff`: the normalization
  `√2` is the only one making the symbol complex linear.
* `TauCeti.SeibergWitten.orientation_deformationSelfDualComplexStructure`: `σ_ξ` carries `o` to the
  complex orientation of `J′`.
* `TauCeti.SeibergWitten.orientation_deformationSelfDualComplexStructure_congr` and
  `TauCeti.SeibergWitten.map_deformationSymbolEquiv_eq_map_deformationSymbolEquiv`: this
  orientation of `ℝ ⊕ Λ⁺` depends neither on `J` nor on `ξ`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford (1990).
* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  (o : Orientation ℝ V (Fin 4)) (hkl : 2 + 2 = finrank ℝ V)

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensional_of_finrank_eq_four : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- **The principal symbol of `δ₀ = (-d*, √2 d⁺)`** at `ξ`:
`σ_ξ(a) = (⟪ξ, a⟫, √2 (ξ ∧ a)⁺)`, where `(ξ ∧ a)⁺ = (ξ ∧ a + ⋆(ξ ∧ a)) / 2` is the self-dual part,
so that the second component is `(√2 / 2) (ξ ∧ a + ⋆(ξ ∧ a))`. -/
def deformationSymbol (ξ : V) : V →ₗ[ℝ] ℝ × ⋀[ℝ]^2 V where
  toFun a := (⟪ξ, a⟫, (√2 / 2) • (ιMulti ℝ 2 ![ξ, a] + o.hodgeStar hkl (ιMulti ℝ 2 ![ξ, a])))
  map_add' a b := by
    simp only [inner_add_right, ιMulti_two_add_right, map_add, Prod.mk_add_mk, smul_add]
    abel_nf
  map_smul' c a := by
    simp only [real_inner_smul_right, ιMulti_two_smul_right, map_smul, ← smul_add, smul_comm c,
      RingHom.id_apply, Prod.smul_mk, smul_eq_mul]

@[simp]
theorem deformationSymbol_apply_fst (ξ a : V) : (deformationSymbol o hkl ξ a).1 = ⟪ξ, a⟫ :=
  (rfl)

@[simp]
theorem deformationSymbol_apply_snd (ξ a : V) :
    (deformationSymbol o hkl ξ a).2 =
      (√2 / 2) • (ιMulti ℝ 2 ![ξ, a] + o.hodgeStar hkl (ιMulti ℝ 2 ![ξ, a])) :=
  (rfl)

section Covariance

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [Fact (finrank ℝ V' = 4)]
  {o' : Orientation ℝ V' (Fin 4)} (hkl' : 2 + 2 = finrank ℝ V')

end Covariance

section ComplexCovariance

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [Fact (finrank ℝ V' = 4)]

end ComplexCovariance

/-! ### The symbol in a positively oriented orthonormal coframe -/

section Coframe

variable {o} {e : OrthonormalBasis (Fin 4) ℝ V} (he : e.toBasis.orientation = o)
include he

end Coframe

/-! ### Complex linearity for the complex orientation -/

section Frame

variable {o} {e : OrthonormalBasis (Fin 4) ℝ V} (he : e.toBasis.orientation = o)
  {J : AlmostComplexStructure V} (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)

include he h₀ h₂

end Frame

end TauCeti.SeibergWitten
