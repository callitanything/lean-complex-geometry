module

import ComplexGeometry.Surface.Bielliptic.Group.SquarePeriods
import ComplexGeometry.Surface.Kodaira.Shear.ShearHomology
public import ComplexGeometry.Algebra.Lattice.Complex.ProductLattice
public import ComplexGeometry.Surface.Kodaira.Shear.ShearQuotient
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Every cyclic torsion order occurs on a primary Kodaira surface
-/

@[expose] public noncomputable section

open Module

namespace ComplexGeometry

/-- The horizontal slope at a period is its real part times the given integer. -/
def squareShear (m : ℕ) : ShearPeriods where
  base := squareLattice
  fiber := squareLattice
  slope := (m : ℂ) • Complex.ofRealCLM.comp Complex.reCLM
  integral u hu v hv := by
    obtain ⟨a, ha⟩ := squareLattice_re_integer ⟨u, hu⟩
    change u.re = a at ha
    change (m : ℂ) * (u.re : ℂ) * v ∈ squareLattice
    rw [ha, Complex.ofReal_intCast, mul_assoc, ← nsmul_eq_mul, ← zsmul_eq_mul]
    exact squareLattice.nsmul_mem (squareLattice.smul_mem a hv) m

theorem squareShear_primary {m : ℕ} (hm : 0 < m) :
    IsPrimaryKodairaSurface (ℂ × ℂ) (squareShear m).Surface := by
  obtain ⟨x, y, hx, hy, _⟩ := squareLattice_periods
  apply (squareShear m).primary x y
  change (m : ℂ) * ((x : ℂ).re : ℂ) * y ≠ (m : ℂ) * ((y : ℂ).re : ℂ) * x
  simp [hx, hy, hm.ne']

theorem squareShear_firstHomology (m : ℕ) :
    Nonempty (FirstHomology (squareShear m).Surface ≃+ (Fin 3 → ℤ) × ZMod m) := by
  obtain ⟨x, y, hx, hy, hxy, hq⟩ := squareLattice_periods
  let d := squareShear m
  have h : d.cross x y - d.cross y x = m • y := by
    apply Subtype.ext
    change (m : ℂ) * ((x : ℂ).re : ℂ) * y - (m : ℂ) * ((y : ℂ).re : ℂ) * x =
      ((m • y : squareLattice) : ℂ)
    simp [hx, hy, nsmul_eq_mul]
  obtain ⟨a⟩ := d.firstHomology x y hxy
  rw [h] at a
  obtain ⟨b⟩ := hq m
  have := ZLattice.module_free ℝ squareLattice
  have := ZLattice.module_finite ℝ squareLattice
  let e := finBasisOfFinrankEq ℤ (squareLattice × ℤ)
    (show finrank ℤ (squareLattice × ℤ) = 3 by
      rw [Module.finrank_prod, ZLattice.rank ℝ squareLattice,
        Complex.finrank_real_complex, Module.finrank_self])
  exact ⟨((a.trans ((AddEquiv.refl _).prodCongr b)).trans AddEquiv.prodAssoc.symm).trans
    (e.equivFun.toAddEquiv.prodCongr (AddEquiv.refl _))⟩

end ComplexGeometry
