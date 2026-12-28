/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorField/Constant.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Constant vector fields on a normed model space

Defines the constant vector field `TauCeti.constVectorField` on a real normed space `E`, its
smoothness, differentiability, vanishing Lie bracket (`TauCeti.mlieBracket_constVectorField`), and
the bundled `C^n` section `TauCeti.constVectorFieldSection`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The constant vector field with value `v` on the model space. -/
noncomputable def constVectorField (v : E) : (z : E) → TangentSpace 𝓘(ℝ, E) z := fun _ ↦ v

/-- The constant vector field with value `v` is the constant function `v`, each tangent space of
`E` being `E` itself. -/
theorem constVectorField_eq (v : E) : constVectorField v = fun _ ↦ v := (rfl)

/-- The constant vector field is smooth as a map on the model space. -/
theorem contDiff_constVectorField (v : E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (constVectorField v) := by
  rw [constVectorField_eq]; exact contDiff_const

end TauCeti
