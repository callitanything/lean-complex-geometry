/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialForm/Interior.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Topology.Algebra.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Interior products of rough differential forms

Insertion of a vector field into the first slot lowers the degree of a bundle-valued form by
one and squares to zero without further continuity assumptions on the coefficient fibres.
Additivity in the field and the form requires `ContinuousAdd` on each fibre, scalar laws require
`ContinuousConstSMul ℝ`, and anticommutation requires `IsTopologicalAddGroup`.
Pullback commutes with insertion of related fields, also within arbitrary sets.
These operations provide the algebraic input for Cartan's calculus and contraction of volume forms.
We use Mathlib's `AlternatingMap.curryLeft` and retain continuity of the remaining variables.
This works for arbitrary topological coefficient fibres without choosing fibre norms. For fixed
normed coefficients on the model space it agrees with `ContinuousAlternatingMap.curryLeft`, and
in the chart at a point it is `curryLeft` of the coordinate expressions of the form and the field.
Consequently the interior product of a differentiable field and a differentiable form is a
differentiable form, and that of a `C^n` field and a `C^n` form is a `C^n` form.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 14.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] {k : ℕ}

/-- Insert a vector field into the first slot of a rough bundle-valued form. The value bundle
is unchanged, and no regularity of the field or the form in the base point is required. -/
def bundleInterior (X : (x : M) → TangentSpace I x)
    (ω : RoughBundleForm I M V (k + 1)) : RoughBundleForm I M V k :=
  fun x ↦ { (ω x).toAlternatingMap.curryLeft (X x) with
    cont := (ω x).cont.comp (by
      apply continuous_pi
      intro i
      cases i using Fin.cases <;> fun_prop) }

section Pullback

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  {W : M' → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)]
  [∀ y, TopologicalSpace (W y)]

end Pullback

section FixedCoefficients

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The interior product of a vector field with a fixed-coefficient form. -/
def RoughForm.interior (X : (x : M) → TangentSpace I x)
    (ω : RoughForm I M F (k + 1)) : RoughForm I M F k :=
  bundleInterior X ω

/-- Evaluation of the interior product is insertion into the first slot. -/
@[simp]
theorem RoughForm.interior_apply (X : (x : M) → TangentSpace I x)
    (ω : RoughForm I M F (k + 1)) (x : M) (v : Fin k → TangentSpace I x) :
    ω.interior X x v = ω x (Matrix.vecCons (X x) v) := (rfl)

end FixedCoefficients

end TauCeti
