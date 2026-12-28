module

public import ComplexGeometry.Algebra.Lattice.Complex.LatticeTrace
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.RingTheory.Complex

/-!
# The index of multiplication on a complex lattice
-/

public section

namespace ComplexGeometry

theorem index_mul_lattice (F : Submodule ℤ ℂ) [DiscreteTopology F] [IsZLattice ℝ F]
    (f : F →+ F) {a : ℂ} (ha : a ≠ 0) (hf : ∀ v : F, (f v : ℂ) = a * v) :
    (f.range.index : ℝ) = ‖a‖ ^ 2 := by
  classical
  let : Module.Free ℤ F := ZLattice.module_free ℝ F
  let : Module.Finite ℤ F := ZLattice.module_finite ℝ F
  let b := Module.Free.chooseBasis ℤ F
  let B := b.ofZLatticeBasis ℝ
  have hfinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hh := congrArg Subtype.val hxy
    rw [hf, hf] at hh
    exact mul_left_cancel₀ ha hh
  let e := AddMonoidHom.ofInjective hfinj
  let N : Submodule ℤ F := f.range.toIntSubmodule
  have hindex : (LinearMap.det f.toIntLinearMap).natAbs = f.range.index := by
    have hh := Submodule.natAbs_det_equiv N e
    change (LinearMap.det f.toIntLinearMap).natAbs = f.range.index at hh
    exact hh
  let A : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ a
  have hmat : (LinearMap.toMatrix b b f.toIntLinearMap).map (Int.castRingHom ℝ) =
      LinearMap.toMatrix B B A := by
    ext i j
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply, Int.coe_castRingHom,
      AddMonoidHom.coe_toIntLinearMap]
    change (b.repr (f (b j)) i : ℝ) = B.repr (a * B j) i
    rw [← b.ofZLatticeBasis_repr_apply ℝ F (f (b j)) i]
    congr 1
    simpa [B] using hf (b j)
  have hdet : ((LinearMap.det f.toIntLinearMap : ℤ) : ℝ) = ‖a‖ ^ 2 := by
    rw [← LinearMap.det_toMatrix b]
    change (Int.castRingHom ℝ) _ = _
    rw [RingHom.map_det]
    change ((LinearMap.toMatrix b b f.toIntLinearMap).map (Int.castRingHom ℝ)).det = _
    rw [hmat, LinearMap.det_toMatrix]
    change Algebra.norm ℝ a = ‖a‖ ^ 2
    rw [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  rw [← hindex]
  have hh : ((LinearMap.det f.toIntLinearMap).natAbs : ℝ) =
      |((LinearMap.det f.toIntLinearMap : ℤ) : ℝ)| := by
    calc
      _ = (((LinearMap.det f.toIntLinearMap).natAbs : ℤ) : ℝ) := by simp only [Int.cast_natCast]
      _ = _ := by rw [Int.natCast_natAbs, Int.cast_abs]
  rw [hh, hdet, abs_of_nonneg (sq_nonneg _)]

end ComplexGeometry
