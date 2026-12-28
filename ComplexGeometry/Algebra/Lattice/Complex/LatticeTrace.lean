module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Complex.Basic

/-!
# Trace of a complex endomorphism preserving a lattice up to denominators

In a real basis from the lattice the diagonal entries are rational. In a
basis obtained by restriction of scalars the trace is twice the real part
of the complex trace.
-/

public section

open Module Function

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem trace_restrictScalars_real (A : E →ₗ[ℂ] E) :
    LinearMap.trace ℝ E (A.restrictScalars ℝ) = 2 * (LinearMap.trace ℂ E A).re := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let b := Module.Free.chooseBasis ℂ E
  let bR := Complex.basisOneI.smulTower b
  rw [LinearMap.trace_eq_matrix_trace ℝ bR, LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    Complex.re_sum, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [bR, Basis.smulTower_repr, Basis.smulTower_apply, LinearMap.coe_restrictScalars,
    Complex.coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one, map_smul,
    smul_apply, Complex.coe_basisOneI_repr, smul_eq_mul,
    one_smul, one_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  ring

theorem trace_rat_of_lattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : E →ₗ[ℂ] E) (hA : ∀ v ∈ L, ∃ m : ℕ, 0 < m ∧ m • A v ∈ L) :
    ∃ q : ℚ, (q : ℝ) = (LinearMap.trace ℂ E A).re := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b := Module.Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ
  have hcoeff (i : Module.Free.ChooseBasisIndex ℤ L) :
      ∃ q : ℚ, (q : ℝ) = B.repr (A (B i)) i := by
    have hBi : B i ∈ L := by
      simpa only [B, Basis.ofZLatticeBasis_apply] using (b i).property
    obtain ⟨m, hm, hmL⟩ := hA (B i) hBi
    have hmL' : m • A (B i) ∈ Submodule.span ℤ (Set.range B) := by
      rw [b.ofZLatticeBasis_span ℝ]
      exact hmL
    obtain ⟨k, hk⟩ := (B.mem_span_iff_repr_mem ℤ _).mp hmL' i
    refine ⟨(k : ℚ) / m, ?_⟩
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    have hk' : (k : ℝ) = (m : ℝ) * B.repr (A (B i)) i := by
      simpa only [map_nsmul, smul_apply, nsmul_eq_mul, Int.cast_ofNat,
        Algebra.algebraMap_eq_smul_one, zsmul_one] using hk
    push_cast
    field_simp
    linarith
  choose q hq using hcoeff
  have htrace : ∃ q : ℚ, (q : ℝ) = LinearMap.trace ℝ E (A.restrictScalars ℝ) := by
    refine ⟨∑ i, q i, ?_⟩
    rw [LinearMap.trace_eq_matrix_trace ℝ B]
    simp only [Rat.cast_sum, hq, Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      LinearMap.coe_restrictScalars]
  obtain ⟨q, hq⟩ := htrace
  refine ⟨q / 2, ?_⟩
  rw [trace_restrictScalars_real] at hq
  push_cast
  linarith

end ComplexGeometry
