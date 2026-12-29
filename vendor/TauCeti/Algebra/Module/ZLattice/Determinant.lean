/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Module/ZLattice/Determinant.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.Rank
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Integral
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.LinearAlgebra.FreeModule.ModN
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import TauCeti.Topology.Algebra.Module.Quotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.GroupTheory.NoncommPiCoprod

/-!
# The determinant and the discriminant group of a lattice

Let `L` be a full `ℤ`-lattice in a finite-dimensional real inner product space `E`, with the
volume measure of the inner product. This file defines the determinant and the discriminant
group of `L`, using that the covolume of the dual lattice `L^∨ = ZLattice.dual L` is the inverse
of the covolume of `L` (`ZLattice.covolume_dual`).

The *determinant* of `L` is `ZLattice.det L = covolume L ^ 2`, the Gram determinant of any
`ℤ`-basis of `L` (`ZLattice.det_eq_det_gram`). The *discriminant group* is the quotient
`ZLattice.DiscriminantGroup L = L^∨ ⧸ (L ∩ L^∨)`; it is defined for every lattice, and for an
integral lattice, where `L ≤ L^∨`, it is the quotient `L^∨ ⧸ L`. By the second isomorphism theorem,
the inclusion `L^∨ ↪ L ⊔ L^∨` identifies `DiscriminantGroup L` with `(L ⊔ L^∨) ⧸ L`
(`ZLattice.discriminantGroupEquivQuotientSup`), so whenever `DiscriminantGroup L` is finite the sum
lattice `L ⊔ L^∨` is discrete if and only if `L` is (`ZLattice.discreteTopology_sup_dual_iff`) and
the dual lattice `L^∨` is discrete (`ZLattice.instDiscreteTopologyDualOfFinite`). For
an integral lattice the discriminant group is finite of order `det L = [L^∨ : L]`
(`ZLattice.IsIntegral.det_eq_card_discriminantGroup`); in particular `det L` is then a positive
integer. Without integrality the discriminant group may be infinite — for `c ℤ ⊆ ℝ` with `c²`
irrational (such as `L = 2^{1/4} ℤ`), the dual `c⁻¹ ℤ` meets `c ℤ` only at `0`, so the discriminant
group and every quotient `L^∨ ⧸ (L^∨ ∩ a L^∨ ∩ L)` are infinite
(`ZLattice.infinite_discriminantGroup_span_singleton_of_irrational_sq`,
`ZLattice.infinite_quotient_smul_dual_inf_of_irrational_sq`) — or trivial without unimodularity, as
happens precisely when `L^∨ < L` (`ZLattice.dual_lt_iff`), for instance for `L = ½ ℤ` with dual
`2 ℤ` (`ZLattice.dual_span_singleton_lt_self_iff`). For an integral full lattice of rank
`n` and a natural number `c ≠ 0`, the quotient `L^∨ / cL` of the dual by the scaled lattice
`cL = (c : ℝ) • L` is finite with `cⁿ |L^∨ / L|` elements.

For an integral lattice, unimodularity `L = L^∨` is equivalent to each of `covolume L = 1`,
`det L = 1` and the triviality of the discriminant group. A unimodular lattice is automatically
discrete and full, and has covolume one with no further assumption
(`ZLattice.IsUnimodular.covolume_eq_one`). Without integrality, a lattice can have trivial
discriminant group without being unimodular: for `½ ℤ ⊆ ℝ`, `L^∨ = 2 ℤ < L`, so the discriminant
group is trivial of order `1` (`ZLattice.instUniqueDiscriminantGroupSpanOneHalf`,
`ZLattice.card_discriminantGroup_span_one_half`).

For an even lattice of even rank `2k`, the signed determinant `(-1)^k det L` is congruent to `0`
or `1` modulo `4`, because the Gram matrix of a `ℤ`-basis is a symmetric integer matrix with even
diagonal (`Matrix.IsSymm.neg_one_pow_mul_det_modEq_zero_or_one`).

## Main definitions

* `ZLattice.det L`: the determinant `covolume L ^ 2` of a lattice.
* `ZLattice.DiscriminantGroup L`: the discriminant group `L^∨ ⧸ (L ∩ L^∨)`.
* `ZLattice.discriminantGroupEquivQuotientSup L`: the `ℤ`-linear equivalence
  `DiscriminantGroup L ≃ₗ[ℤ] ↥(L ⊔ L^∨) ⧸ L.submoduleOf (L ⊔ L^∨)`.
* `ZLattice.discriminantGroupComapEquiv L e`: the `ℤ`-linear equivalence of discriminant groups
  induced by a linear isometry equivalence `e`.

## Main statements

* `ZLattice.det_eq_det_gram`: `det L` is the Gram determinant of any `ℤ`-basis of `L`.
* `ZLattice.det_dual`: `det L^∨ = (det L)⁻¹`.
* `ZLattice.dual_lt_iff`: `L^∨ < L` if and only if `DiscriminantGroup L` is a subsingleton and `L`
  is not integral.
* `ZLattice.discreteTopology_sup_dual_iff`: when `DiscriminantGroup L` is finite, `L ⊔ L^∨` is
  discrete if and only if `L` is.
* `ZLattice.instDiscreteTopologyDualOfFinite`: when `DiscriminantGroup L` is finite, `L^∨` is
  discrete.
* `ZLattice.card_discriminantGroup_comap`: the order of the discriminant group is invariant under
  linear isometry equivalences.
* `ZLattice.IsIntegral.det_eq_card_discriminantGroup`: for integral `L`, `det L = |L^∨ ⧸ L|`.
* `ZLattice.IsIntegral.finite_discriminantGroup`: for integral `L`, `L^∨ ⧸ L` is finite.
* `ZLattice.IsIntegral.one_le_det`: for integral `L`, `1 ≤ det L`.
* `ZLattice.IsIntegral.one_le_covolume`: a full integral lattice has covolume at least one.
* `ZLattice.IsIntegral.det_toMatrix_integralForm`: for integral `L`, the integer Gram matrix of
  any `ℤ`-basis has determinant `|L^∨ ⧸ L|`.
* `ZLattice.IsIntegral.card_quotient_smul_submoduleOf_dual`,
  `ZLattice.IsIntegral.finite_quotient_smul_submoduleOf_dual`: for an integral full lattice `L`
  of rank `n` and `c ≠ 0`, the quotient `L^∨ / cL` is finite with `cⁿ |L^∨ / L|` elements.
* `ZLattice.infinite_quotient_smul_dual_inf_of_irrational_sq`,
  `ZLattice.infinite_discriminantGroup_span_singleton_of_irrational_sq`: when `c²` is irrational,
  the discriminant group of `c ℤ ⊆ ℝ` and every quotient `L^∨ ⧸ (L^∨ ∩ a L^∨ ∩ L)` are infinite.
* `ZLattice.subsingleton_discriminantGroup_span_singleton_iff`: criterion on `c : ℝ` for `c ℤ ⊆ ℝ`
  to have trivial discriminant group.
* `ZLattice.rank_discriminantGroup_le`: the discriminant group of a full lattice of rank `n` is
  generated by `n` elements.
* `ZLattice.IsUnimodular.subsingleton_discriminantGroup`,
  `ZLattice.IsUnimodular.card_discriminantGroup_eq_one`: a unimodular lattice has trivial
  discriminant group of order `1`.
* `ZLattice.instUniqueDiscriminantGroupSpanOneHalf`,
  `ZLattice.card_discriminantGroup_span_one_half`: the non-integral lattice `½ ℤ ⊆ ℝ` has trivial
  discriminant group of order `1`.
* `ZLattice.IsIntegral.isUnimodular_iff_covolume_eq_one`,
  `ZLattice.IsIntegral.isUnimodular_iff_det_eq_one`,
  `ZLattice.IsIntegral.isUnimodular_iff_subsingleton_discriminantGroup`: the forms of
  unimodularity for an integral lattice.
* `ZLattice.IsEven.neg_one_pow_mul_card_discriminantGroup_modEq_zero_or_one`: for an even
  lattice of rank `2k`, `(-1)^k det L ≡ 0` or `1` modulo `4`.

## References

* W. Ebeling, *Lattices and Codes*, 3rd ed., Springer, 2013, Chapter 1.
-/

public section

open Module Submodule MeasureTheory

namespace ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### The discriminant group -/

section DiscriminantGroup

variable {L : Submodule ℤ E}

section FiniteDimensional

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]

end FiniteDimensional

end DiscriminantGroup

/-! ### The determinant -/

section Determinant

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The determinant of a lattice `L`: the square of its covolume. For a full lattice it is the Gram
determinant of any `ℤ`-basis of `L` (`det_eq_det_gram`), and for an integral lattice it is the
order of the discriminant group (`IsIntegral.det_eq_card_discriminantGroup`). -/
noncomputable def det (L : Submodule ℤ E) : ℝ :=
  covolume L ^ 2

/-- The determinant of a lattice is the square of its covolume. -/
theorem det_def (L : Submodule ℤ E) : det L = covolume L ^ 2 :=
  (rfl)

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The determinant of a full lattice is positive. -/
theorem det_pos : 0 < det L :=
  pow_pos (covolume_pos L volume) 2

/-- The determinant of the dual of a full lattice is the inverse of its determinant. -/
@[simp]
theorem det_dual : det (dual L) = (det L)⁻¹ := by
  rw [det_def, det_def, covolume_dual, inv_pow]

variable {L}

/-! ### Unimodular lattices -/

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- A unimodular lattice has covolume one. -/
theorem IsUnimodular.covolume_eq_one (h : IsUnimodular L) : covolume L = 1 := by
  have := h.isIntegral.discreteTopology
  have : IsZLattice ℝ L := ⟨h.span_eq_top⟩
  have hdet : det L * det L = 1 := by
    conv_lhs => enter [1]; rw [isUnimodular_iff_eq_dual.mp h, det_dual]
    exact inv_mul_cancel₀ (det_pos L).ne'
  rwa [← sq, pow_eq_one_iff_of_nonneg (det_pos L).le two_ne_zero, det_def,
    pow_eq_one_iff_of_nonneg (covolume_pos L volume).le two_ne_zero] at hdet

end Determinant

section DualQuotient

open scoped Pointwise

variable [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

end DualQuotient

end ZLattice
