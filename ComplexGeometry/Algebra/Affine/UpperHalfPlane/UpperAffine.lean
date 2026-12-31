module

public import ComplexGeometry.Algebra.Affine.FiberMap

/-!
# Triangular affine transformations preserving the upper half-plane

The real dilation and horizontal translation are recorded separately from
the complex slope and translation in the fiber.
-/

@[expose] public noncomputable section

namespace ComplexGeometry

@[ext] structure UpperAffine where
  a : ℝ
  b : ℝ
  r : ℂ
  s : ℂ
  t : ℂ
  pos : 0 < a
  unit : r ≠ 0

namespace UpperAffine

variable (g h : UpperAffine)

def affine : AffineFiberMap := ⟨g.a, g.b, g.r, g.s, g.t⟩

def shift (b : ℝ) (s t : ℂ) : UpperAffine := ⟨1, b, 1, s, t, one_pos, one_ne_zero⟩

def scale (a : ℝ) (r t : ℂ) (ha : 0 < a) (hr : r ≠ 0) : UpperAffine :=
  ⟨a, 0, r, 0, t, ha, hr⟩

instance : One UpperAffine := ⟨shift 0 0 0⟩

instance : Mul UpperAffine where
  mul g h := ⟨g.a * h.a, g.a * h.b + g.b, g.r * h.r, g.r * h.s + g.s * h.a,
    g.r * h.t + g.s * h.b + g.t, mul_pos g.pos h.pos, mul_ne_zero g.unit h.unit⟩

instance : Inv UpperAffine where
  inv g := ⟨g.a⁻¹, -(g.a⁻¹ * g.b), g.r⁻¹, -(g.r⁻¹ * g.s * (g.a : ℂ)⁻¹),
    g.r⁻¹ * g.s * (g.a : ℂ)⁻¹ * g.b - g.r⁻¹ * g.t, inv_pos.mpr g.pos, inv_ne_zero g.unit⟩

@[simp] theorem one_a : (1 : UpperAffine).a = 1 := rfl
@[simp] theorem one_b : (1 : UpperAffine).b = 0 := rfl
@[simp] theorem one_r : (1 : UpperAffine).r = 1 := rfl
@[simp] theorem one_s : (1 : UpperAffine).s = 0 := rfl
@[simp] theorem one_t : (1 : UpperAffine).t = 0 := rfl

@[simp] theorem mul_a : (g * h).a = g.a * h.a := rfl
@[simp] theorem mul_b : (g * h).b = g.a * h.b + g.b := rfl
@[simp] theorem mul_r : (g * h).r = g.r * h.r := rfl
@[simp] theorem mul_s : (g * h).s = g.r * h.s + g.s * h.a := rfl
@[simp] theorem mul_t : (g * h).t = g.r * h.t + g.s * h.b + g.t := rfl

@[simp] theorem inv_a : g⁻¹.a = g.a⁻¹ := rfl
@[simp] theorem inv_b : g⁻¹.b = -(g.a⁻¹ * g.b) := rfl
@[simp] theorem inv_r : g⁻¹.r = g.r⁻¹ := rfl
@[simp] theorem inv_s : g⁻¹.s = -(g.r⁻¹ * g.s * (g.a : ℂ)⁻¹) := rfl
@[simp] theorem inv_t : g⁻¹.t = g.r⁻¹ * g.s * (g.a : ℂ)⁻¹ * g.b - g.r⁻¹ * g.t := rfl

theorem a_ne : (g.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr g.pos.ne'

instance : Group UpperAffine where
  one_mul g := by apply UpperAffine.ext <;> simp
  mul_one g := by apply UpperAffine.ext <;> simp
  mul_assoc g h k := by apply UpperAffine.ext <;> simp <;> ring
  inv_mul_cancel g := by
    apply UpperAffine.ext <;> simp [g.pos.ne', g.unit]
    ring

def det : UpperAffine →* ℂ where
  toFun g := g.a * g.r
  map_one' := by simp
  map_mul' g h := by simp; ring

theorem det_ne : det g ≠ 0 := mul_ne_zero g.a_ne g.unit

theorem det_shift (b : ℝ) (s t : ℂ) : det (shift b s t) = 1 := by simp [det, shift]

theorem affine_mul (x : ℂ × ℂ) : (g * h).affine.apply x = g.affine.apply (h.affine.apply x) := by
  apply Prod.ext <;> simp [affine, AffineFiberMap.apply] <;> ring

theorem affine_im (x : ℂ × ℂ) : (g.affine.apply x).1.im = g.a * x.1.im := by
  simp [affine, AffineFiberMap.apply]

end UpperAffine

end ComplexGeometry
