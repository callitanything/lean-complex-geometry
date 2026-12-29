/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Alternating/Wedge/Specializations.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Scalar and algebra-valued wedge products

The ordinary wedge of real-valued forms and the wedge of forms valued in a normed real algebra
are the multiplication specializations of the paired wedge. They use its determinant
normalization: the wedge of two one-forms evaluates as a two-term determinant. The scalar
product is graded commutative, while the algebra-valued product is graded commutative when
the algebra is commutative.

The convention follows John M. Lee, *Introduction to Smooth Manifolds*, second edition,
Chapter 14. The underlying paired construction is `ContinuousAlternatingMap.pairedWedge`.
-/

public section

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
variable {k l m : ℕ}

namespace ContinuousAlternatingMap

/-- The real-valued wedge product, normalized so that the wedge of two covectors is their
two-term determinant. -/
noncomputable def wedge (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    E [⋀^Fin (k + l)]→L[ℝ] ℝ :=
  pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ ψ

/-- The real wedge is the paired wedge for multiplication. -/
theorem wedge_def (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    wedge φ ψ =
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ ψ :=
  wedge.eq_def φ ψ

/-- The real wedge is additive in its first argument. -/
@[simp]
theorem wedge_add_left (φ φ' : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    wedge (φ + φ') ψ = wedge φ ψ + wedge φ' ψ :=
  pairedWedge_add_left _ _ _ _ _

/-- The real wedge is additive in its second argument. -/
@[simp]
theorem wedge_add_right (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ ψ' : E [⋀^Fin l]→L[ℝ] ℝ) :
    wedge φ (ψ + ψ') = wedge φ ψ + wedge φ ψ' :=
  pairedWedge_add_right _ _ _ _ _

/-- The real wedge respects scalar multiplication in its first argument. -/
@[simp]
theorem wedge_smul_left (c : ℝ) (φ : E [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : E [⋀^Fin l]→L[ℝ] ℝ) : wedge (c • φ) ψ = c • wedge φ ψ :=
  pairedWedge_smul_left _ _ _ _ _

/-- The real wedge respects scalar multiplication in its second argument. -/
@[simp]
theorem wedge_smul_right (c : ℝ) (φ : E [⋀^Fin k]→L[ℝ] ℝ)
    (ψ : E [⋀^Fin l]→L[ℝ] ℝ) : wedge φ (c • ψ) = c • wedge φ ψ :=
  pairedWedge_smul_right _ _ _ _ _

end ContinuousAlternatingMap
