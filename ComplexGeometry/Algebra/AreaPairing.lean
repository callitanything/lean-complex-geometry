module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Alternating pairings of a complex lattice
-/

public section

namespace ComplexGeometry

theorem area_ne_zero_basis {B : Submodule ℤ ℂ} [DiscreteTopology B] [IsZLattice ℝ B]
    (b : Module.Basis (Fin 2) ℤ B) :
    star (b 0 : ℂ) * (b 1 : ℂ) - star (b 1 : ℂ) * (b 0 : ℂ) ≠ 0 := by
  let r := b.ofZLatticeBasis ℝ
  have hdet := (Complex.basisOneI.isUnit_det r).ne_zero
  have hcoeff : (b 0 : ℂ).re * (b 1 : ℂ).im - (b 1 : ℂ).re * (b 0 : ℂ).im ≠ 0 := by
    simpa [Module.Basis.det_apply, Module.Basis.toMatrix_apply, Matrix.det_fin_two,
      Complex.coe_basisOneI_repr, r] using hdet
  intro hzero
  have him := congrArg Complex.im hzero
  simp [Complex.mul_im, Complex.sub_im] at him
  apply hcoeff
  nlinarith

/-- The skew part of complex conjugate multiplication spans all
complex-valued alternating pairings of a full plane lattice. -/
theorem exists_area_coefficient {B : Submodule ℤ ℂ} [DiscreteTopology B]
    [IsZLattice ℝ B] (p : B → B → ℂ)
    (ha : ∀ u v w, p (u + v) w = p u w + p v w)
    (hs : ∀ u v, p u v = -p v u) :
    ∃ c : ℂ, ∀ u v : B, p u v =
      c * star (u : ℂ) * (v : ℂ) - c * star (v : ℂ) * (u : ℂ) := by
  classical
  let : Module.Free ℤ B := ZLattice.module_free ℝ B
  let : Module.Finite ℤ B := ZLattice.module_finite ℝ B
  let b := Module.finBasisOfFinrankEq ℤ B
    (show Module.finrank ℤ B = 2 by rw [ZLattice.rank ℝ B, Complex.finrank_real_complex])
  let D : ℂ := star (b 0 : ℂ) * (b 1 : ℂ) - star (b 1 : ℂ) * (b 0 : ℂ)
  have hD : D ≠ 0 := area_ne_zero_basis b
  have hzero (v : B) : p 0 v = 0 := by
    have hh := ha 0 0 v
    simp only [zero_add] at hh
    have hh' : p 0 v + p 0 v = p 0 v + 0 := by simpa using hh.symm
    exact add_left_cancel hh'
  have hadd (u v w : B) : p u (v + w) = p u v + p u w := by
    rw [hs, ha, hs v u, hs w u]
    abel
  have hdiag (v : B) : p v v = 0 := by
    have hh := hs v v
    have hh' : (2 : ℂ) * p v v = 0 := by linear_combination hh
    exact (mul_eq_zero.mp hh').resolve_left (by norm_num)
  have hsmul (k : ℤ) (u v : B) : p (k • u) v = k • p u v := by
    let f : B →+ ℂ :=
      { toFun := fun x ↦ p x v
        map_zero' := hzero v
        map_add' := fun x y ↦ ha x y v }
    exact f.map_zsmul k u
  have hsmul' (k : ℤ) (u v : B) : p u (k • v) = k • p u v := by
    rw [hs, hsmul, hs v u, smul_neg, neg_neg]
  refine ⟨p (b 0) (b 1) / D, ?_⟩
  intro u v
  have hu := (b.sum_repr u).symm
  have hv := (b.sum_repr v).symm
  simp only [Fin.sum_univ_two] at hu hv
  rw [hu, hv]
  simp only [ha, hadd, hsmul, hsmul', hdiag, hs (b 1) (b 0), Submodule.coe_add,
    Submodule.coe_smul_of_tower, zsmul_eq_mul]
  simp only [star_add, star_mul, star_intCast]
  field_simp [hD]
  dsimp [D]
  ring

end ComplexGeometry
