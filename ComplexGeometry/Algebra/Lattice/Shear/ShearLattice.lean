module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.UpperCommutator
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Shear lattices on the three-dimensional height levels

The normal form places the first generator before the second. Interchanging
them changes the central coordinate by a multiple of the integral twist.
-/

@[expose] public noncomputable section

open Function Set
open scoped commutatorElement

namespace ComplexGeometry

structure ShearLattice where
  u : Fin 2 → ℝ
  v : Fin 2 → ℝ
  c : Fin 2 → ℝ
  r : ℤ
  D : ℝ
  twist : r ≠ 0
  nz : D ≠ 0
  area : v 0 * u 1 - v 1 * u 0 = r * D

namespace ShearLattice

open UpperAffine

variable (d : ShearLattice)

def cast (l : Fin 2 → ℤ) : Fin 2 → ℝ := fun i ↦ l i

def base (x : Fin 2 → ℝ) : ℝ := x 0 * d.u 0 + x 1 * d.u 1

def slope (x : Fin 2 → ℝ) : ℝ := x 0 * d.v 0 + x 1 * d.v 1

def quadratic (x : Fin 2 → ℝ) : ℝ :=
  x 0 * (x 0 - 1) / 2 * d.u 0 * d.v 0 +
  x 1 * (x 1 - 1) / 2 * d.u 1 * d.v 1 + x 0 * x 1 * d.v 0 * d.u 1

def offset (x : Fin 2 → ℝ) : ℝ := x 0 * d.c 0 + x 1 * d.c 1 + d.quadratic x

def element (l : Fin 2 → ℤ) (k : ℤ) : UpperAffine :=
  shift (d.base (cast l)) (d.slope (cast l)) (d.offset (cast l) + k * d.D : ℝ)

private theorem offset_add (x y : Fin 2 → ℝ) :
    d.offset x + d.offset y + d.slope x * d.base y =
      d.offset (x + y) - d.r * d.D * x 1 * y 0 := by
  simp only [offset, quadratic, slope, base, Pi.add_apply, ← d.area]
  ring

theorem cast_add (x y : Fin 2 → ℤ) : cast (x + y) = cast x + cast y := by
  funext i
  simp [cast]

theorem one : d.element 0 0 = 1 := by
  apply UpperAffine.ext <;> simp [element, base, slope, cast, shift, offset, quadratic]

theorem mul (l m : Fin 2 → ℤ) (k h : ℤ) :
    d.element l k * d.element m h = d.element (l + m) (k + h - d.r * l 1 * m 0) := by
  have hb : d.base (cast (l + m)) = d.base (cast l) + d.base (cast m) := by
    simp [base, cast_add]; ring
  have hs : d.slope (cast (l + m)) = d.slope (cast l) + d.slope (cast m) := by
    simp [slope, cast_add]; ring
  apply UpperAffine.ext <;> simp [element, shift, hb, hs, add_comm]
  have he := congrArg Complex.ofReal (d.offset_add (cast l) (cast m))
  push_cast at he
  rw [cast_add]
  simp only [cast] at he ⊢
  linear_combination he

theorem inv (l : Fin 2 → ℤ) (k : ℤ) :
    (d.element l k)⁻¹ = d.element (-l) (-k - d.r * l 1 * l 0) := by
  apply inv_eq_of_mul_eq_one_right
  rw [d.mul, add_neg_cancel, Pi.neg_apply]
  convert d.one using 2
  ring

def group : Subgroup UpperAffine where
  carrier := {g | ∃ (l : Fin 2 → ℤ) (k : ℤ), d.element l k = g}
  one_mem' := ⟨0, 0, d.one⟩
  mul_mem' := by
    rintro _ _ ⟨l, k, rfl⟩ ⟨m, h, rfl⟩
    exact ⟨_, _, (d.mul l m k h).symm⟩
  inv_mem' := by
    rintro _ ⟨l, k, rfl⟩
    exact ⟨_, _, (d.inv l k).symm⟩

theorem le_ker : d.group ≤ diagonal.ker := by
  rintro _ ⟨l, k, rfl⟩
  exact (mem_diagonal_ker _).mpr ⟨rfl, rfl⟩

def period (l : Fin 2 → ℤ) (k : ℤ) : d.group := ⟨d.element l k, l, k, rfl⟩

theorem exists_period (g : d.group) : ∃ l k, d.period l k = g := by
  obtain ⟨l, k, h⟩ := g.property
  exact ⟨l, k, Subtype.ext h⟩

theorem mul_period (l m : Fin 2 → ℤ) (k h : ℤ) :
    d.period l k * d.period m h = d.period (l + m) (k + h - d.r * l 1 * m 0) :=
  Subtype.ext (d.mul l m k h)

end ShearLattice

end ComplexGeometry
