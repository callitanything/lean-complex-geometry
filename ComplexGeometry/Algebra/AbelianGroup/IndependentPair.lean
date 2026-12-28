module

public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair
public import Mathlib.Analysis.Complex.Basic

/-!
# Images of an integral basis under an additive injection have no rational ratio
-/

public section

open Function

namespace ComplexGeometry

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  {g d d' z : G}

theorem IsIntegerBasisPair.left_ne_zero (h : IsIntegerBasisPair g d) : g ≠ 0 := by
  intro hg
  have he : (1 : ℤ) • g + (0 : ℤ) • d = (0 : ℤ) • g + (0 : ℤ) • d := by
    simp [hg]
  have hc := (h.eq_coords he).1
  exact one_ne_zero hc

theorem IsIntegerBasisPair.ne_rat_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : IsIntegerBasisPair g d) (f : G →+ V) (hf : Injective f) (q : ℚ) :
    (q : ℂ) • f g ≠ f d := by
  intro he
  have hden : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
  have hc : (q.num : ℂ) • f g = (q.den : ℂ) • f d := by
    calc
      _ = (q.den : ℂ) • ((q : ℂ) • f g) := by
        rw [smul_smul, Rat.cast_def]
        congr 1
        field_simp
      _ = _ := by rw [he]
  have hz : q.num • g = (q.den : ℤ) • d := by
    apply hf
    simpa only [map_zsmul, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul, natCast_zsmul, map_nsmul] using hc
  have hb : q.num • g + (0 : ℤ) • d = (0 : ℤ) • g + (q.den : ℤ) • d := by
    simpa using hz
  have hzero := (h.eq_coords hb).2.symm
  exact (Int.natCast_ne_zero.mpr q.den_nz) hzero

end ComplexGeometry
