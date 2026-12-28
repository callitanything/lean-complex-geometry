/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/ComplexShape/Signs.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.ComplexShapeSigns
public import Mathlib.Algebra.Homology.HasNoLoop
public import Mathlib.CategoryTheory.GradedObject.Monoidal

/-!
# Computations for additive total-complex shapes

The total-complex shape induced by tensor signs adds the two input indices.
This characteristic equation is independent of the category or bifunctor
used to form a total complex. Tensor signs change sign along every relation, so a complex shape
with tensor signs has no loops.

Mathlib supplies tensor signs for `ComplexShape.down ℕ` and `ComplexShape.up ℤ`; the instance
`ComplexShape.instTensorSignsDownInt` supplies the sign `ε p = (-1)^p` on `ComplexShape.down ℤ`, so
that chain complexes indexed by `ℤ`, such as Floer complexes graded by an index, have tensor
products with the Koszul differential `d (x ⊗ y) = d x ⊗ y + (-1)^p x ⊗ d y`. The instance
`ComplexShape.instTotalComplexShapeSymmetryDownInt` adds the Koszul sign `(-1)^(p q)` relating the
total complexes of a bicomplex indexed by `ℤ` and of its flip (`ComplexShape.σ_down_ℤ`), the
chain-complex counterpart of Mathlib's instance for `ComplexShape.up ℤ`, whose sign is
`ComplexShape.σ_up_ℤ`; it gives the signed interchange of the factors of tensor products of such
chain complexes. The signs on
`ComplexShape.down ℤ` and on `ComplexShape.up ℤ` are symmetric in the two factors
(`TotalComplexShapeSymmetrySymmetry`).

The instance `HomologicalComplex₂.totalComplexShapeSymmetryDownNat` identifies the total
complexes of a first-quadrant bicomplex and of its flip by the Koszul sign `(-1)^(p*q)` in
bidegree `(p, q)`. It is the natural-number analogue of Mathlib's `TotalComplexShapeSymmetry`
instance for cochain complexes indexed by `ℤ`, and adapts its sign calculation
(`ComplexShape.σ_down_ℕ`). These signs are also symmetric in the two factors.

Tensor signs on a complex shape `c` are also tensor signs on the opposite shape `c.symm`, with the
same signs, and a `TotalComplexShapeSymmetry c c c` gives one for `c.symm` with the same signs
`σ`. Bicomplexes with values in an opposite category have the opposite shapes, so these instances
equip them with total complexes and their symmetries.

The shape `ComplexShape.up ℕ` of cochain complexes indexed by `ℕ` is the opposite of
`ComplexShape.down ℕ`, so the instances `HomologicalComplex₂.tensorSignsUpNat` and
`HomologicalComplex₂.totalComplexShapeSymmetryUpNat` are those of `ComplexShape.down ℕ`
transported to it: the sign `(-1)ⁿ` in degree `n` (`ComplexShape.ε_up_ℕ`) and the Koszul sign
`(-1)^(p*q)` in bidegree `(p, q)` (`ComplexShape.σ_up_ℕ`). They give first-quadrant bicomplexes
with cohomological differentials total complexes indexed by `ℕ`, and identify them with the total
complexes of their flips.
-/

public section

namespace ComplexShape

section Symm

variable {I : Type*} [AddMonoid I] (c : ComplexShape I) [c.TensorSigns]

end Symm

end ComplexShape

namespace HomologicalComplex₂

/-- The total complexes of a first-quadrant bicomplex and its flip are identified by the Koszul
sign `(-1)^(p*q)` on the term in bidegree `(p, q)`. -/
instance totalComplexShapeSymmetryDownNat :
    TotalComplexShapeSymmetry (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    rintro p _ rfl q
    dsimp
    rw [mul_one, Nat.add_mul, one_mul, pow_add]
    ac_rfl
  σ_ε₂ := by
    rintro p q _ rfl
    dsimp
    rw [one_mul, Nat.mul_add, Nat.mul_one, pow_add, mul_assoc, Int.units_mul_self, mul_one]

/-- The Koszul symmetry sign on `ComplexShape.down ℕ` in bidegree `(p, q)` is `(-1)^(p q)`. -/
@[simp]
theorem _root_.ComplexShape.σ_down_ℕ (p q : ℕ) :
    ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q =
      (-1 : ℤˣ) ^ (p * q) :=
  rfl

/-- As an integer, the Koszul symmetry sign on `ComplexShape.down ℕ` in bidegree `(p, q)` is
`(-1)^(p * q)`. -/
theorem _root_.ComplexShape.val_σ_down_ℕ (p q : ℕ) :
    (ComplexShape.σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q : ℤ) =
      (-1 : ℤ) ^ (p * q) := by
  simp

end HomologicalComplex₂
