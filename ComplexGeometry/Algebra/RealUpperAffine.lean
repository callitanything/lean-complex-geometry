module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Positive real affine transformations with the discrete topology

The topology records continuation of a fixed transition, even if the
affine group of the developing map is dense in the usual topology.
-/

@[expose] public noncomputable section

open Function Filter
open scoped Topology

namespace ComplexGeometry

@[ext] structure RealUpperAffine where
  a : ℝ
  b : ℝ
  pos : 0 < a

namespace RealUpperAffine

instance : TopologicalSpace RealUpperAffine := ⊥
instance : DiscreteTopology RealUpperAffine := ⟨rfl⟩

instance : One RealUpperAffine := ⟨⟨1, 0, one_pos⟩⟩
instance : Mul RealUpperAffine where
  mul g h := ⟨g.a * h.a, g.a * h.b + g.b, mul_pos g.pos h.pos⟩
instance : Inv RealUpperAffine where
  inv g := ⟨g.a⁻¹, -(g.a⁻¹ * g.b), inv_pos.mpr g.pos⟩

instance : Group RealUpperAffine where
  one_mul g := by
    apply RealUpperAffine.ext
    · exact one_mul g.a
    change 1 * g.b + 0 = g.b
    simp
  mul_one g := by
    apply RealUpperAffine.ext
    · exact mul_one g.a
    change g.a * 0 + g.b = g.b
    simp
  mul_assoc g h k := by
    apply RealUpperAffine.ext
    · exact mul_assoc g.a h.a k.a
    change g.a * h.a * k.b + (g.a * h.b + g.b) = g.a * (h.a * k.b + h.b) + g.b
    ring
  inv_mul_cancel g := by
    apply RealUpperAffine.ext
    · exact inv_mul_cancel₀ g.pos.ne'
    exact add_neg_cancel (g.a⁻¹ * g.b)

def act (g : RealUpperAffine) (z : ℂ) := g.a * z + g.b

theorem act_one (z : ℂ) : (1 : RealUpperAffine).act z = z := by
  change (↑(1 : ℝ) : ℂ) * z + ↑(0 : ℝ) = z
  simp

theorem act_mul (g h : RealUpperAffine) (z : ℂ) :
    (g * h).act z = g.act (h.act z) := by
  change ↑(g.a * h.a) * z + ↑(g.a * h.b + g.b) = ↑g.a * (↑h.a * z + ↑h.b) + ↑g.b
  push_cast
  ring

theorem act_im (g : RealUpperAffine) (z : ℂ) : (g.act z).im = g.a * z.im := by
  simp [act]

theorem act_log (g : RealUpperAffine) {z : ℂ} (hz : 0 < z.im) :
    Real.log (g.act z).im = Real.log g.a + Real.log z.im := by
  rw [act_im, Real.log_mul g.pos.ne' hz.ne']

theorem ext_germ {X : Type*} [TopologicalSpace X] {x : X} {w : X → ℂ}
    (hw : ¬ ∀ᶠ y in 𝓝 x, w y = w x) {g h : RealUpperAffine}
    (he : ∀ᶠ y in 𝓝 x, g.act (w y) = h.act (w y)) : g = h := by
  have hx := he.self_of_nhds
  have ha : (g.a : ℂ) = h.a := by
    by_contra hn
    apply hw
    filter_upwards [he] with y hy
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hn)
    unfold act at hx hy
    linear_combination hy - hx
  apply RealUpperAffine.ext (Complex.ofReal_injective ha)
  unfold act at hx
  rw [ha] at hx
  exact Complex.ofReal_injective (add_left_cancel hx)

end RealUpperAffine

end ComplexGeometry
