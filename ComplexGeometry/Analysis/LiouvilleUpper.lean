module

public import Mathlib.Analysis.Complex.Liouville

/-!
# Entire functions taking values in the upper half-plane
-/

public section

open Function Set

namespace ComplexGeometry

theorem eq_of_entire_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hu : ∀ x, 0 < (f x).im) (x y : E) :
    f x = f y := by
  let g : E → ℂ := fun z ↦ f z + Complex.I
  have hn (z : E) : 1 ≤ ‖g z‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    apply le_trans _ (le_abs_self _)
    simpa [g] using (hu z).le
  have hg : Differentiable ℂ (fun z ↦ (g z)⁻¹) :=
    (hf.add_const Complex.I).inv fun z ↦ norm_pos_iff.mp (by linarith [hn z])
  have hb : Bornology.IsBounded (range (fun z ↦ (g z)⁻¹)) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
    exact (inv_le_one₀ (by linarith [hn z])).mpr (hn z)
  exact add_right_cancel (inv_injective (hg.apply_eq_apply_of_bounded hb x y))

end ComplexGeometry
