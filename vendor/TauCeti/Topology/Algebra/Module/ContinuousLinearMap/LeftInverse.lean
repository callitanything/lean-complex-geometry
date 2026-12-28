/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/ContinuousLinearMap/LeftInverse.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Topology.Algebra.Module.Complement

/-!
# Left inverses for triangular operators

An operator on a product which retains the first coordinate admits a continuous linear
left inverse exactly when its restriction to the second factor does. This is the linear
algebra of the differential of a parameter-preserving family of immersions.

The construction uses Mathlib's `ContinuousLinearMap.HasLeftInverse`: subtract the
contribution of the first coordinate, then apply a left inverse on the second factor.

Given an operator `L : E →L[R] F` and an auxiliary operator `P : F →L[R] Y` with `P ∘ L`
invertible, `ContinuousLinearMap.leftInverseAlong L P = (P ∘ L)⁻¹ P` is the left inverse of `L`
along `ker P`: its kernel is `ker P` (`ContinuousLinearMap.ker_leftInverseAlong`), it is the only
continuous left inverse of `L` vanishing on `ker P` (`ContinuousLinearMap.eq_leftInverseAlong`),
and as a linear map it is Mathlib's `LinearMap.linearProjOfIsCompl`
(`ContinuousLinearMap.toLinearMap_leftInverseAlong`). Moreover `ker P` is a topological complement
of the range of `L` (`ContinuousLinearMap.isTopCompl_range_ker_of_isInvertible_comp`), and
`1 - L (P ∘ L)⁻¹ P` is the projection onto `ker P` along that range
(`ContinuousLinearMap.id_sub_comp_leftInverseAlong_eq_projectionL`). Writing `Π` for this
projection, every vector splits as `y = L ((P ∘ L)⁻¹ P y) + Π y`
(`ContinuousLinearMap.apply_leftInverseAlong_add_projectionOntoL`), and Mathlib's splitting
`ContinuousLinearEquiv.equivOfRightInverse` of `F` for `P` and its right inverse `L ∘ (P ∘ L)⁻¹`
is `y ↦ (P y, Π y)` (`ContinuousLinearMap.snd_equivOfRightInverse_eq_projectionOntoL`). The
equation `L f + S = 0` holds exactly when `f = -(P ∘ L)⁻¹ P S` and `Π S` vanishes
(`ContinuousLinearMap.apply_add_eq_zero_iff`). The Banach-space and parameter-family theory of
this construction is in `TauCeti.Analysis.Normed.Operator.Splitting.RangeComplement`.

A continuous linear injection of a space into a finite-dimensional space of strictly larger
dimension over a complete field has a continuous left inverse and a nonzero continuous covector
annihilating its range (`ContinuousLinearMap.exists_leftInverse_ne_zero_comp_eq_zero`).

The chosen continuous linear left inverse `P` of `L` satisfies `P ∘ L = id`
(`ContinuousLinearMap.HasLeftInverse.leftInverse_comp`), so every continuous linear map `ℓ` out of
the source of `L` factors through `L` as `ℓ = (ℓ ∘ P) ∘ L`
(`ContinuousLinearMap.HasLeftInverse.comp_leftInverse_comp`).

A space with a continuous linear map into a complete space that has a continuous linear left
inverse is complete (`ContinuousLinearMap.HasLeftInverse.completeSpace`), as a retract of a
complete space; this needs uniform additive groups, but no separation and no norm.
-/

public section

namespace ContinuousLinearMap

variable {R E F G : Type*} [Ring R]
  [TopologicalSpace E] [AddCommGroup E] [Module R E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F]
  [TopologicalSpace G] [AddCommGroup G] [Module R G] [IsTopologicalAddGroup G]

section Uniform

variable {R E F : Type*} [Semiring R]
  [UniformSpace E] [AddCommGroup E] [IsUniformAddGroup E] [Module R E]
  [UniformSpace F] [AddCommGroup F] [IsUniformAddGroup F] [Module R F]

/-- The source of a continuous linear map between uniform additive groups which has a continuous
linear left inverse is complete when the target is. -/
theorem HasLeftInverse.completeSpace [CompleteSpace F] {L : E →L[R] F} (hL : L.HasLeftInverse) :
    CompleteSpace E :=
  .of_comp_eq_id hL.leftInverse L hL.leftInverse_leftInverse.comp_eq_id
    hL.leftInverse.continuous L.uniformContinuous

end Uniform

section Comp

variable {R E F G : Type*} [Semiring R]
  [TopologicalSpace E] [AddCommMonoid E] [Module R E]
  [TopologicalSpace F] [AddCommMonoid F] [Module R F]
  [TopologicalSpace G] [AddCommMonoid G] [Module R G]

end Comp

section FiniteDimensional

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F]

end FiniteDimensional

section LeftInverseAlong

open Function

variable {R E F Y : Type*} [Ring R]
  [AddCommGroup E] [TopologicalSpace E] [Module R E]
  [AddCommGroup F] [TopologicalSpace F] [Module R F]
  [AddCommGroup Y] [TopologicalSpace Y] [Module R Y]
  {L : E →L[R] F} {P : F →L[R] Y}

/-- The left inverse `(P ∘ L)⁻¹ ∘ P` of `L` along the kernel of `P`. It is a left inverse of
`L` with kernel `ker P` whenever `P ∘ L` is invertible
(`ContinuousLinearMap.leftInverseAlong_comp_self`,
`ContinuousLinearMap.ker_leftInverseAlong`), and otherwise a junk value built from the total
inverse `ContinuousLinearMap.inverse`. -/
noncomputable def leftInverseAlong (L : E →L[R] F) (P : F →L[R] Y) : F →L[R] E :=
  (P ∘L L).inverse ∘L P

/-- The defining formula of the left inverse along `ker P`. -/
theorem leftInverseAlong_def (L : E →L[R] F) (P : F →L[R] Y) :
    leftInverseAlong L P = (P ∘L L).inverse ∘L P :=
  (rfl)

/-- The value of the left inverse along `ker P`. -/
theorem leftInverseAlong_apply (L : E →L[R] F) (P : F →L[R] Y) (f : F) :
    leftInverseAlong L P f = (P ∘L L).inverse (P f) :=
  (rfl)

/-- `(P ∘ L)⁻¹ P` is a left inverse of `L`. -/
@[simp]
theorem leftInverseAlong_apply_self (h : (P ∘L L).IsInvertible) (x : E) :
    leftInverseAlong L P (L x) = x := by
  simpa [leftInverseAlong_apply] using h.inverse_apply_self x

variable [IsTopologicalAddGroup F]

end LeftInverseAlong

end ContinuousLinearMap
