module

import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealAffineCharacter
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealUpperAffine

/-!
# Changing real affine coordinates

The slope of the coordinate change can be negative. This allows
comparison of abstract group actions before choosing an upper half-plane.
-/

@[expose] public noncomputable section

namespace ComplexGeometry.RealUpperAffine

/-- For nonzero u, conjugate by the map sending z to u z + v. -/
def rebase (u v : ℝ) : RealUpperAffine →* RealUpperAffine where
  toFun g := ⟨g.a, u * g.b + (1 - g.a) * v, g.pos⟩
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp; ring

@[simp] theorem rebase_a (u v : ℝ) (g : RealUpperAffine) : (rebase u v g).a = g.a := rfl

@[simp] theorem rebase_b (u v : ℝ) (g : RealUpperAffine) :
    (rebase u v g).b = u * g.b + (1 - g.a) * v := rfl

theorem rebase_act (u v : ℝ) (g : RealUpperAffine) (z : ℂ) :
    (rebase u v g).act (u * z + v) = u * g.act z + v := by
  simp only [act,rebase_a,rebase_b]
  push_cast
  ring

theorem rebase_comp (u v w t : ℝ) (g : RealUpperAffine) :
    rebase u v (rebase w t g) = rebase (u * w) (u * t + v) g := by
  ext <;> simp; ring

theorem rebase_inv {u : ℝ} (hu : u ≠ 0) (v : ℝ) (g : RealUpperAffine) :
    rebase u⁻¹ (-(u⁻¹ * v)) (rebase u v g) = g := by
  rw [rebase_comp, inv_mul_cancel₀ hu, add_neg_cancel]
  ext <;> simp

theorem rebase_of_pos {u : ℝ} (hu : 0 < u) (v : ℝ) (g : RealUpperAffine) :
    rebase u v g = (⟨u,v,hu⟩ : RealUpperAffine) * g * (⟨u,v,hu⟩ : RealUpperAffine)⁻¹ := by
  ext <;> simp <;> field_simp; ring

/-- One point of the open half-plane determines an affine transformation
once its image is specified. -/
theorem ext_of_act_eq {g h : RealUpperAffine} {z : ℂ} (hz : 0 < z.im)
    (he : g.act z = h.act z) : g = h := by
  have ha : g.a = h.a := mul_right_cancel₀ hz.ne'
    ((g.act_im z).symm.trans ((congrArg Complex.im he).trans (h.act_im z)))
  apply RealUpperAffine.ext ha
  rw [act, act, ha] at he
  exact Complex.ofReal_injective (add_left_cancel he)

end ComplexGeometry.RealUpperAffine
