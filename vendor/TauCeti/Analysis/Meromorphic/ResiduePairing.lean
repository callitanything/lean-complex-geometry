/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Meromorphic/ResiduePairing.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Contour.Residue.Germ
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Residue duality for the order filtration of meromorphic germs

In the coordinate `z - a`, the pairing of meromorphic function germs with coefficients of
meromorphic differentials is `(φ, ψ) ↦ Res_a(φ ψ dz)`. Its annihilator of the lattice of germs
of order at least `n` is exactly the lattice of order at least `-n`. In particular the
holomorphic lattice is its own annihilator. The sign comes from the fact that residue reads
order `-1`, whereas a product of nonnegative order has zero residue.

Consequently residue descends to a nondegenerate pairing between the order windows
`orderGE a n / orderGE a m` and `orderGE a (-m) / orderGE a (-n)`. The quotients below use
comaps to regard the denominator as a submodule of the numerator. For `n ≤ m` these are the
usual quotients of nested lattices. For example, principal parts with poles of order at
most `N` pair with holomorphic differential coefficients modulo those vanishing to order `N`.
These are the local annihilator and nondegeneracy statements used in residue duality for
divisor sheaves; no global cohomological duality is asserted here.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, GTM 81, §17 (residue duality).
-/

public noncomputable section

namespace TauCeti.meromorphicGerms

variable {a : ℂ}

/-- The residue pairing of a meromorphic function germ and a meromorphic differential
coefficient, in the coordinate `z - a`. -/
def residuePairing (a : ℂ) : LinearMap.BilinForm ℂ (meromorphicGerms ℂ a) :=
  (LinearMap.mul ℂ (meromorphicGerms ℂ a)).compr₂ (residue a)

/-- The pairing is the residue of the product, not the residue of `φ dψ`. -/
@[simp]
theorem residuePairing_apply (φ ψ : meromorphicGerms ℂ a) :
    residuePairing a φ ψ = residue a (φ * ψ) :=
  (rfl)

/-- A product of germs whose orders have nonnegative sum has zero residue. -/
theorem residue_mul_eq_zero_of_mem_orderGE {φ ψ : meromorphicGerms ℂ a} {n m : ℤ}
    (hφ : φ ∈ orderGE a n) (hψ : ψ ∈ orderGE a m) (hnm : 0 ≤ n + m) :
    residue a (φ * ψ) = 0 := by
  have hprod : φ * ψ ∈ orderGE a 0 := by
    rw [mem_orderGE, order_mul]
    exact (WithTop.coe_le_coe.mpr hnm).trans
      (by simpa only [WithTop.coe_add] using
        add_le_add ((mem_orderGE _ _).1 hφ) ((mem_orderGE _ _).1 hψ))
  exact (residue_eq_zero_iff_of_mem_orderGE_neg_one _
    (orderGE_antitone a (by omega) hprod)).2 hprod

/-! ## Pairing quotient windows -/

end TauCeti.meromorphicGerms
