module

import ComplexGeometry.Analysis.Jacobian.TriangularJacobian
public import ComplexGeometry.Analysis.PuncturedSpace.Hopf
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Affine shear groups on the complex plane

The two periods of a transformation record its image of the origin.
The linear term in the second coordinate is real linear in
the horizontal period. It can be antiholomorphic in that parameter.
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

/-- Two period lattices and an additive family of slopes with integral cross terms. -/
structure ShearPeriods where
  base : Submodule ℤ ℂ
  fiber : Submodule ℤ ℂ
  [baseDiscrete : DiscreteTopology base]
  [fiberDiscrete : DiscreteTopology fiber]
  [baseFull : IsZLattice ℝ base]
  [fiberFull : IsZLattice ℝ fiber]
  slope : ℂ →L[ℝ] ℂ
  integral : ∀ u ∈ base, ∀ v ∈ base, slope u * v ∈ fiber

attribute [instance] ShearPeriods.baseDiscrete ShearPeriods.fiberDiscrete
  ShearPeriods.baseFull ShearPeriods.fiberFull

namespace ShearPeriods

variable (d : ShearPeriods)

/-- A shear followed by translations in both coordinates. -/
@[ext] structure Shift where
  u : d.base
  v : d.fiber

def cross (a b : d.base) : d.fiber :=
  ⟨d.slope a * b, d.integral _ a.property _ b.property⟩

instance instOneShift : One d.Shift := ⟨⟨0, 0⟩⟩
instance instMulShift : Mul d.Shift := ⟨fun g h ↦ ⟨g.u + h.u, g.v + h.v + d.cross g.u h.u⟩⟩
instance instInvShift : Inv d.Shift := ⟨fun g ↦ ⟨-g.u, -g.v + d.cross g.u g.u⟩⟩

@[simp] theorem one_u : (1 : d.Shift).u = 0 := rfl
@[simp] theorem one_v : (1 : d.Shift).v = 0 := rfl
@[simp] theorem mul_u (g h : d.Shift) : (g * h).u = g.u + h.u := rfl
@[simp] theorem mul_v (g h : d.Shift) : (g * h).v = g.v + h.v + d.cross g.u h.u := rfl
@[simp] theorem inv_u (g : d.Shift) : (g⁻¹).u = -g.u := rfl
@[simp] theorem inv_v (g : d.Shift) : (g⁻¹).v = -g.v + d.cross g.u g.u := rfl

instance instGroupShift : Group d.Shift where
  one_mul g := by
    apply Shift.ext <;> apply Subtype.ext <;> simp [cross]
  mul_one g := by
    apply Shift.ext <;> apply Subtype.ext <;> simp [cross]
  mul_assoc g h k := by
    apply Shift.ext <;> apply Subtype.ext <;> simp [cross] <;> ring
  inv_mul_cancel g := by
    apply Shift.ext <;> apply Subtype.ext <;> simp [cross]

instance instMulActionShift : MulAction d.Shift (ℂ × ℂ) where
  smul g x := (x.1 + g.u, x.2 + (d.slope g.u * x.1 + g.v))
  one_smul x := by
    change (x.1 + ((0 : d.base) : ℂ), x.2 + (d.slope (0 : d.base) * x.1 + (0 : d.fiber))) = x
    simp
  mul_smul g h x := by
    change (x.1 + ((g.u + h.u : d.base) : ℂ),
      x.2 + (d.slope (g.u + h.u : d.base) * x.1 +
      ((g.v + h.v + d.cross g.u h.u : d.fiber) : ℂ))) =
      (x.1 + h.u + g.u, x.2 + (d.slope h.u * x.1 + h.v) +
        (d.slope g.u * (x.1 + h.u) + g.v))
    apply Prod.ext <;> simp [cross] <;> ring

variable {d}

theorem smul_apply (g : d.Shift) (x : ℂ × ℂ) :
    g • x = (x.1 + g.u, x.2 + (d.slope g.u * x.1 + g.v)) := rfl

theorem shift_contDiff (g : d.Shift) : ContDiff ℂ ∞ (fun x : ℂ × ℂ ↦ g • x) := by
  simp_rw [smul_apply]
  fun_prop

theorem shift_jacobian (g : d.Shift) (x : ℂ × ℂ) :
    jacobian (fun z : ℂ × ℂ ↦ g • z) x = 1 := by
  simpa only [one_mul, smul_apply] using jacobian_triangular 1 g.u 1
    (g := fun z ↦ d.slope g.u * z + g.v) (z := x) (by fun_prop)

instance instContinuousConstSMulShift : ContinuousConstSMul d.Shift (ℂ × ℂ) :=
  ⟨fun g ↦ (shift_contDiff g).continuous⟩

instance instContMDiffConstSMulShift : ContMDiffConstSMul 𝓘(ℂ, ℂ × ℂ) ∞ d.Shift (ℂ × ℂ) :=
  ⟨fun g ↦ contMDiff_iff_contDiff.mpr (shift_contDiff g)⟩

instance instIsCancelSMulShift : IsCancelSMul d.Shift (ℂ × ℂ) := by
  constructor
  intro g h x he
  have hu : g.u = h.u := Subtype.ext (add_left_cancel (congrArg Prod.fst he))
  apply Shift.ext hu
  apply Subtype.ext
  have hv := congrArg Prod.snd he
  simpa only [smul_apply, hu, add_right_inj] using hv

theorem not_commutative (u v : d.base) (h : d.slope u * v ≠ d.slope v * u) :
    ¬IsMulCommutative d.Shift := by
  intro hc
  let g : d.Shift := ⟨u, 0⟩
  let k : d.Shift := ⟨v, 0⟩
  have he := congrArg Shift.v (mul_comm' g k)
  change (0 : d.fiber) + 0 + d.cross u v = 0 + 0 + d.cross v u at he
  exact h (congrArg Subtype.val (add_left_cancel he))

end ShearPeriods

end ComplexGeometry
