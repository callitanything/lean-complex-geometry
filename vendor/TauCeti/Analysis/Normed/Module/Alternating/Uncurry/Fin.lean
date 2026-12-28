/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Alternating/Uncurry/Fin.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import TauCeti.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Alternatization and interior products

For a continuous linear map `f : E →L[𝕜] E [⋀^Fin (n + 1)]→L[𝕜] F` and a vector `y`, the two ways
of combining the alternatization `ContinuousAlternatingMap.alternatizeUncurryFin` with the
interior product `ι_y = ContinuousAlternatingMap.curryLeft · y` add up to evaluation at `y`:

`alternatizeUncurryFin (ι_y ∘ f) + ι_y (alternatizeUncurryFin f) = f y`.

Applied to the derivative `f = Dω(x)` of a differential form, this is the pointwise form of
Cartan's formula `d ι_y + ι_y d = L_y` for the constant vector field `y`. It is the algebraic
identity behind the homotopy formula of the Poincaré lemma.

Up to the factor `n!`, `alternatizeUncurryFin f` is also the signed sum over all permutations of
the uncurried map `v ↦ f (v 0) (Fin.tail v)`. This expresses it as an alternatization and lets it
be combined with other permutation sums, such as those defining wedge products.

## Main declarations

* `ContinuousAlternatingMap.alternatizeUncurryFin_neg`,
  `ContinuousAlternatingMap.alternatizeUncurryFin_sub`: alternatization commutes with negation
  and subtraction, complementing Mathlib's `alternatizeUncurryFin_add`.
* `ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft_comp_add_curryLeft`: the identity
  above.
* `ContinuousAlternatingMap.sum_neg_one_pow_smul_sum_removeNth_eq_zero_of_symmetric`: twice
  alternating a symmetric bilinear form times an alternating map gives zero, written as an
  explicit double sum.
* `ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft_comp`: alternating contractions with
  `A v` gives the derivative at the identity, in the direction `A`, of pullback of alternating
  maps, over any nontrivially normed field.
* `ContinuousAlternatingMap.alternatizeUncurryFin_compContinuousLinearMap`: alternatization
  commutes with pullback along a continuous linear map.
* `ContinuousAlternatingMap.alternatizeUncurryFin_fderivCompContinuousLinearMap_comp_apply`: the
  alternation of the derivative of pullback composed with a bilinear map `h` only sees the
  antisymmetric part of `h`.
* `ContinuousAlternatingMap.sub_compContinuousLinearMap_id_sub_smulRight`: for `P = id - l ⊗ e`,
  `f - f ∘ P = l ∧ ((ι_e f) ∘ P)`.
* `ContinuousAlternatingMap.factorial_smul_alternatizeUncurryFin_apply`: the permutation-sum
  formula.
* `ContinuousAlternatingMap.alternatizeUncurryFin_apply_eq_inv_factorial_smul_sum`: the same
  formula normalized by `n!`, in characteristic zero.
-/

public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ}

namespace ContinuousAlternatingMap

/-- Alternatization commutes with pullback along a continuous linear map `L`: pulling back the
alternatization of `f` is alternatizing `f` with its argument and its values pulled back. Applied
to the derivative of a differential form, this is the pointwise linear case of the naturality of
the exterior derivative. -/
theorem alternatizeUncurryFin_compContinuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) (L : E' →L[𝕜] E) :
    (alternatizeUncurryFin f).compContinuousLinearMap L =
      alternatizeUncurryFin (compContinuousLinearMapCLM L ∘L f ∘L L) := by
  ext v
  simp +unfoldPartialApp [alternatizeUncurryFin_apply, Fin.removeNth, Function.comp_def]

end ContinuousAlternatingMap
