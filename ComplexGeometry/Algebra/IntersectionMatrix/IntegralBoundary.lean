module

import ComplexGeometry.Algebra.IntersectionMatrix.UpperApproximation
import ComplexGeometry.Algebra.IntersectionMatrix.BoundaryEstimate
public import Mathlib.Basic.Real.Basic
import ComplexGeometry.Algebra.IntersectionMatrix.BoundarySlope

/-!
# Integral pairs with nonpositive square and large Riemann–Roch term
-/

@[expose] public noncomputable section

namespace ComplexGeometry.BinaryIntersection

variable {a b c : ℤ}

/-- The coefficients can be chosen positive. The second pairing has
strictly negative sign even when the square is exactly zero. -/
theorem exists_pair_of_strict_index (ha : 0 < a) (hb : b < 0) (hd : a * c < b ^ 2)
    (T : ℤ) (N : ℝ) :
    ∃ n m : ℤ, 0 < n ∧ 0 < m ∧ N < n ∧ 0 < a * n + b * m ∧ b * n + c * m < 0 ∧
      n * (a * n + b * m) + m * (b * n + c * m) ≤ 0 ∧
      T < n * (a * n + b * m) + m * (b * n + c * m) - (b * n + c * m) := by
  have hb' : (b : ℝ) < 0 := by exact_mod_cast hb
  obtain ⟨r,hr,hz,hu,hv⟩ := exists_boundary_slope (a := a) (c := c)
    (by exact_mod_cast ha) hb' (by exact_mod_cast hd)
  let P : ℝ := -b / (a + b * r)
  let Q : ℝ := 2 * (|(c : ℝ)| + |(T : ℝ)|) / (-(b + c * r))
  obtain ⟨n,m,hn,hm,hne,he,hl⟩ := exists_upper_approximation hr (max N (max P Q))
  rw [max_lt_iff,max_lt_iff] at hne
  have hi := boundary_estimate hb' hz T ((div_lt_iff₀ hu).mp hne.2.1)
    ((div_lt_iff₀ (neg_pos.mpr hv)).mp hne.2.2) he hl
  refine ⟨n,m,hn,hm,hne.1,?_⟩
  exact_mod_cast hi

end ComplexGeometry.BinaryIntersection
