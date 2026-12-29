/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/FDeriv/Add.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Differentiability of sums and of linear families of functions

If each summand `f i : E → F` (`i ∈ s`) is uniformly approximable on `K ⊆ E` to arbitrary accuracy
by functions `𝕜`-differentiable on `Ω ⊆ E`, then the finite sum `∑ i ∈ s, f i` is likewise
uniformly approximable on `K` by functions `𝕜`-differentiable on `Ω`
(`TauCeti.exists_differentiableOn_norm_sum_sub_lt`).

For a linear family of functions `P : Λ →ₗ[R] E → F`, moving the parameter from `p` to
`p + s • q` subtracts `s • P q` from `g - P p` (`LinearMap.sub_map_add_smul`), and so subtracts
`s • d(P q)_x` from the differential of `g - P p` at `x` (`LinearMap.fderiv_sub_map_add_smul`).

The derivative of a point `u + μ • (u' - u)` of the segment between two differentiable maps is the
corresponding point of the segment between their derivatives
(`TauCeti.fderiv_add_smul_sub_apply`).

The derivative of the composition `y ↦ f (c - y)` with a point reflection is `-f'(c - y)`
(`TauCeti.fderiv_comp_const_sub`).

Subtracting a constant does not change the derivative, as an equality of functions
(`TauCeti.fderiv_sub_const_fun`).

The determinant of `1 - Dg_y` is `(-1) ^ dim E` times the Jacobian determinant at `y` of the
displacement `z ↦ g z - z`, whose zeros are the fixed points of `g`
(`TauCeti.det_one_sub_fderiv_eq_neg_one_pow_mul`).

If `f (x + a) = f x + b` for every `x`, then the derivative of `f` is invariant under the
translation by `a` (`TauCeti.fderiv_add_eq_of_forall_add_eq_add`).

The affine map `z ↦ w + A (z - c)` given by a continuous linear map `A` has derivative `A`
everywhere (`ContinuousLinearMap.hasFDerivAt_const_add_comp_sub`).
-/

public section

namespace TauCeti

/-- The determinant of `1 - Dg_y` is `(-1) ^ dim E` times the Jacobian determinant at `y` of the
displacement `z ↦ g z - z`. -/
theorem det_one_sub_fderiv_eq_neg_one_pow_mul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {g : E → E} {y : E} (hg : DifferentiableAt 𝕜 g y) :
    (1 - fderiv 𝕜 g y).det =
      (-1) ^ Module.finrank 𝕜 E * LinearMap.det (fderiv 𝕜 (fun z ↦ g z - z) y : E →ₗ[𝕜] E) := by
  rw [fderiv_fun_sub hg differentiableAt_fun_id, fderiv_fun_id, ← LinearMap.det_smul,
    ContinuousLinearMap.det]
  congr 1
  ext z
  simp

end TauCeti

namespace ContinuousLinearMap

/-- The affine map `z ↦ w + A (z - c)` has derivative `A` everywhere. -/
theorem hasFDerivAt_const_add_comp_sub {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A : E →L[𝕜] F) (w : F) (c x : E) : HasFDerivAt (fun z ↦ w + A (z - c)) A x :=
  (hasFDerivAt_const_add_iff w).2 ((hasFDerivAt_comp_sub c).2 A.hasFDerivAt)

end ContinuousLinearMap

namespace LinearMap

end LinearMap
