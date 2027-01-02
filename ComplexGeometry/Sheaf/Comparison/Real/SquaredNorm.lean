module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary

/-!
# The alternating area in the real part of a threefold difference
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped ComplexConjugate

/-- A primitive for the imaginary difference of half squared norms.
On holomorphic inputs the conjugated difference will be locally constant. -/
def squareDifference (x y : ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * Complex.I * conj (y - x) * (y + x)

theorem squareDifference_im (x y : ℂ) :
    (squareDifference x y).im = ‖y‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 := by
  simp only [squareDifference, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.add_im,Complex.add_re,Complex.sub_im,Complex.sub_re,Complex.conj_re,
    Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem squareDifference_re (x y : ℂ) :
    (squareDifference x y).re = (y * conj x).im := by
  simp only [squareDifference,Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.add_im,Complex.add_re,Complex.sub_im,Complex.sub_re,Complex.conj_re,
    Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The first jump occurs in the conjugated factor. -/
theorem squareDifference_triple (x y z : ℂ) :
    (squareDifference x y + squareDifference y z - squareDifference x z).re =
      ((z - y) * conj (y - x)).im := by
  rw [Complex.sub_re,Complex.add_re,squareDifference_re,squareDifference_re,squareDifference_re]
  simp only [Complex.mul_im,Complex.sub_im,Complex.sub_re,Complex.conj_re,Complex.conj_im]
  ring

end ComplexGeometry
