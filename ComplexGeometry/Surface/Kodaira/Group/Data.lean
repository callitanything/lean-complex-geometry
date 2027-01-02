module

import ComplexGeometry.Algebra.Lattice.Complex.AreaPairing
import ComplexGeometry.Analysis.Jacobian.TriangularJacobian
public import ComplexGeometry.Analysis.PuncturedSpace.Hopf
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Affine period groups for principal elliptic bundles

The vertical displacement at the origin is specified modulo the fiber
lattice. The offsets need not be additive, even modulo that lattice.
-/

@[expose] public noncomputable section

open Module
open scoped Manifold ContDiff

namespace ComplexGeometry

/-- The compatibility condition is precisely closure under composition.
The coefficient may vanish, including the torus case. -/
structure KodairaData where
  base : Submodule ℤ ℂ
  fiber : Submodule ℤ ℂ
  [baseDiscrete : DiscreteTopology base]
  [fiberDiscrete : DiscreteTopology fiber]
  [baseFull : IsZLattice ℝ base]
  [fiberFull : IsZLattice ℝ fiber]
  c : ℂ
  q : base → ℂ
  integral : ∀ u v : base, c * star (u : ℂ) * (v : ℂ) + q u + q v - q (u + v) ∈ fiber

attribute [instance] KodairaData.baseDiscrete KodairaData.fiberDiscrete
  KodairaData.baseFull KodairaData.fiberFull

namespace KodairaData

variable (d : KodairaData)

theorem q_zero : d.q 0 ∈ d.fiber := by simpa using d.integral 0 0

/-- A lift of a horizontal period, with an allowed vertical displacement. -/
@[ext] structure Shift where
  u : d.base
  v : ℂ
  mem : v - d.q u ∈ d.fiber

instance instOneShift : One d.Shift := ⟨⟨0, 0, by simpa using d.fiber.neg_mem d.q_zero⟩⟩

instance instMulShift : Mul d.Shift where
  mul g h := ⟨g.u + h.u, g.v + h.v + d.c * star (g.u : ℂ) * (h.u : ℂ), by
    convert d.fiber.add_mem (d.fiber.add_mem g.mem h.mem) (d.integral g.u h.u) using 1
    ring⟩

instance instInvShift : Inv d.Shift where
  inv g := ⟨-g.u, -g.v + d.c * star (g.u : ℂ) * (g.u : ℂ), by
    have h := d.integral g.u (-g.u)
    rw [add_neg_cancel, Submodule.coe_neg] at h
    convert d.fiber.neg_mem (d.fiber.add_mem (d.fiber.add_mem g.mem h) d.q_zero) using 1
    ring⟩

@[simp] theorem one_u : (1 : d.Shift).u = 0 := rfl
@[simp] theorem one_v : (1 : d.Shift).v = 0 := rfl
@[simp] theorem mul_u (g h : d.Shift) : (g * h).u = g.u + h.u := rfl
@[simp] theorem mul_v (g h : d.Shift) :
    (g * h).v = g.v + h.v + d.c * star (g.u : ℂ) * (h.u : ℂ) := rfl
@[simp] theorem inv_u (g : d.Shift) : (g⁻¹).u = -g.u := rfl
@[simp] theorem inv_v (g : d.Shift) :
    (g⁻¹).v = -g.v + d.c * star (g.u : ℂ) * (g.u : ℂ) := rfl

instance instGroupShift : Group d.Shift where
  one_mul g := by apply Shift.ext <;> simp
  mul_one g := by apply Shift.ext <;> simp
  mul_assoc g h k := by
    apply Shift.ext <;> simp [add_assoc]
    ring
  inv_mul_cancel g := by apply Shift.ext <;> simp

instance instMulActionShift : MulAction d.Shift (ℂ × ℂ) where
  smul g x := (x.1 + g.u, x.2 + (d.c * star (g.u : ℂ) * x.1 + g.v))
  one_smul x := by
    change (x.1 + ((1 : d.Shift).u : ℂ), x.2 + (d.c * star ((1 : d.Shift).u : ℂ) *
      x.1 + (1 : d.Shift).v)) = x
    simp
  mul_smul g h x := by
    change (x.1 + ((g * h).u : ℂ), x.2 + (d.c * star ((g * h).u : ℂ) * x.1 + (g * h).v)) =
      (x.1 + h.u + g.u, x.2 + (d.c * star (h.u : ℂ) * x.1 + h.v) +
        (d.c * star (g.u : ℂ) * (x.1 + h.u) + g.v))
    apply Prod.ext <;> simp <;> ring

variable {d}

theorem smul_apply (g : d.Shift) (x : ℂ × ℂ) :
    g • x = (x.1 + g.u, x.2 + (d.c * star (g.u : ℂ) * x.1 + g.v)) := rfl

def lift (d : KodairaData) (u : d.base) : d.Shift := ⟨u, d.q u, by simp⟩

theorem commutative_iff (d : KodairaData) : IsMulCommutative d.Shift ↔ d.c = 0 := by
  constructor
  · intro h
    let : Module.Free ℤ d.base := ZLattice.module_free ℝ d.base
    let : Module.Finite ℤ d.base := ZLattice.module_finite ℝ d.base
    let b := finBasisOfFinrankEq ℤ d.base
      (show finrank ℤ d.base = 2 by rw [ZLattice.rank ℝ d.base, Complex.finrank_real_complex])
    have he := congrArg Shift.v (mul_comm' (d.lift (b 0)) (d.lift (b 1)))
    simp only [mul_v, lift] at he
    apply (mul_eq_zero.mp _).resolve_right (area_ne_zero_basis b)
    linear_combination he
  · intro h
    exact ⟨⟨fun g k ↦ by apply Shift.ext <;> simp [h, add_comm]⟩⟩

theorem shift_contDiff (g : d.Shift) : ContDiff ℂ ∞ (fun x : ℂ × ℂ ↦ g • x) := by
  simp_rw [smul_apply]
  fun_prop

theorem shift_jacobian (g : d.Shift) (x : ℂ × ℂ) :
    jacobian (fun z : ℂ × ℂ ↦ g • z) x = 1 := by
  simpa only [one_mul, smul_apply] using jacobian_triangular 1 g.u 1
    (g := fun z ↦ d.c * star (g.u : ℂ) * z + g.v) (z := x) (by fun_prop)

instance instContinuousConstSMulShift : ContinuousConstSMul d.Shift (ℂ × ℂ) :=
  ⟨fun g ↦ (shift_contDiff g).continuous⟩

instance instContMDiffConstSMulShift : ContMDiffConstSMul 𝓘(ℂ, ℂ × ℂ) ∞ d.Shift (ℂ × ℂ) :=
  ⟨fun g ↦ contMDiff_iff_contDiff.mpr (shift_contDiff g)⟩

instance instIsCancelSMulShift : IsCancelSMul d.Shift (ℂ × ℂ) := by
  constructor
  intro g h x he
  have hu : g.u = h.u := Subtype.ext (add_left_cancel (congrArg Prod.fst he))
  apply Shift.ext hu
  have hv := congrArg Prod.snd he
  simpa only [smul_apply, hu, add_right_inj] using hv

end KodairaData

end ComplexGeometry
