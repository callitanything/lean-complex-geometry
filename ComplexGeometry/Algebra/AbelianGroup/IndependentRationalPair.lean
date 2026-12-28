module

public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Algebra.Field.Rat

/-!
# Rational independence of a pair of integral generators
-/

public section

open Function

namespace ComplexGeometry

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]
  {g d : G} (h : IsIntegerBasisPair g d) (f : G →+ V)

include h in
theorem IsIntegerBasisPair.linearIndependent_rational (hf : Function.Injective f) :
    LinearIndependent ℚ ![f g, f d] := by
  rw [linearIndependent_fin2]
  constructor
  · intro he
    have hd : d = 0 := hf (by simpa using he)
    have hb : (0 : ℤ) • g + (1 : ℤ) • d = (0 : ℤ) • g + (0 : ℤ) • d := by simp [hd]
    exact one_ne_zero (h.eq_coords hb).2
  · intro q he
    change q • f d = f g at he
    have hc : (q.num : ℚ) • f d = (q.den : ℚ) • f g := by
      calc
        _ = (q.den : ℚ) • (q • f d) := by
          rw [smul_smul, ← q.num_div_den]
          simp [mul_comm]
        _ = _ := by rw [he]
    have hz : q.num • d = (q.den : ℤ) • g := by
      apply hf
      simpa only [map_zsmul, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul,
        natCast_zsmul, map_nsmul] using hc
    have hb : (0 : ℤ) • g + q.num • d = (q.den : ℤ) • g + (0 : ℤ) • d := by
      simpa using hz
    have hzero := (h.eq_coords hb).1.symm
    exact (Int.natCast_ne_zero.mpr q.den_nz) hzero

end ComplexGeometry
