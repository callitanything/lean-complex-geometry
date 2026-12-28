/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/SpecialFunctions/Complex/PolarCoord.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The differential of the complex polar parametrization

The Cartesian polar map has differential `fderivComplexPolarCoordSymm` at every real radius
and angle. Its differential is bijective at nonzero radius. The translated polar map is smooth
even at zero radius. Its radial and angular derivative vectors give the pullback Euclidean metric
`dr² + r² dθ²`, which is invariant under angular translations.
-/

public noncomputable section

namespace TauCeti

open scoped ContDiff RealInnerProductSpace

open Complex

/-- The translated inverse complex polar map is smooth, including at zero radius. -/
theorem contDiff_add_polarCoord_symm (z₀ : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p ↦ z₀ + Complex.polarCoord.symm p) := by
  simp only [Complex.polarCoord_symm_apply, ← Complex.ofRealCLM_apply]
  fun_prop

/-- The differential of the Cartesian polar parametrization in radius and angle coordinates. -/
def fderivComplexPolarCoordSymm (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (fderivPolarCoordSymm x)

/-- The derivative of the translated inverse complex polar-coordinate map at any `(r, θ)`.
No restriction to the positive-radius chart is needed for this derivative formula. -/
theorem hasFDerivAt_add_polarCoord_symm (p : ℝ × ℝ) (z₀ : ℂ) :
    HasFDerivAt (fun p ↦ z₀ + Complex.polarCoord.symm p)
      (fderivComplexPolarCoordSymm p) p :=
  (Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (hasFDerivAt_polarCoord_symm p)).const_add z₀

/-- The polar differential applied to a radial and angular tangent vector. -/
@[simp] theorem fderivComplexPolarCoordSymm_apply (x v : ℝ × ℝ) :
    fderivComplexPolarCoordSymm x v =
      ⟨Real.cos x.2 * v.1 - x.1 * Real.sin x.2 * v.2,
        Real.sin x.2 * v.1 + x.1 * Real.cos x.2 * v.2⟩ := by
  apply Complex.ext <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, fderivComplexPolarCoordSymm,
      fderivPolarCoordSymm, Matrix.toLin_finTwoProd_toContinuousLinearMap,
      Complex.equivRealProdCLM_symm_apply,
      sub_eq_add_neg]

/-- The radial derivative of the inverse polar-coordinate map, expressed as a complex number,
is the unit vector at the given angle. -/
theorem fderivComplexPolarCoordSymm_apply_one_zero (p : ℝ × ℝ) :
    fderivComplexPolarCoordSymm p (1, 0) =
      Complex.exp (p.2 * I) := by
  apply Complex.ext <;>
    simp [fderivComplexPolarCoordSymm_apply, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- The angular derivative of the inverse polar-coordinate map, expressed as a complex number,
is the tangent vector to the circle with the given radius and angle. -/
theorem fderivComplexPolarCoordSymm_apply_zero_one (p : ℝ × ℝ) :
    fderivComplexPolarCoordSymm p (0, 1) =
      circleMap 0 p.1 p.2 * I := by
  apply Complex.ext <;>
    simp [fderivComplexPolarCoordSymm_apply, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, circleMap]

end TauCeti
