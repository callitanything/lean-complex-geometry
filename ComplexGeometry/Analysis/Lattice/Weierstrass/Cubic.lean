module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# Factorization of a singular Weierstrass cubic
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

/-- If the discriminant vanishes, the cubic has a double root, allowing
also the case of a triple root. -/
theorem exists_double_root_of_discriminant_eq_zero {a b : ℂ}
    (hd : a ^ 3 - 27 * b ^ 2 = 0) :
    ∃ c : ℂ, ∀ w : ℂ, 4 * w ^ 3 - a * w - b = (w - c) ^ 2 * (4 * (w + 2 * c)) := by
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := by simpa using hd
    exact ⟨0,fun w ↦ by rw [hb]; ring⟩
  let c := -3 * b / (2 * a)
  have ha' : a = 12 * c ^ 2 := by
    unfold c
    field_simp
    linear_combination 4 * hd
  have hb' : b = -8 * c ^ 3 := by
    unfold c
    field_simp
    linear_combination 8 * b * hd
  refine ⟨c,fun w ↦ ?_⟩
  rw [ha',hb']
  ring

end ComplexGeometry
