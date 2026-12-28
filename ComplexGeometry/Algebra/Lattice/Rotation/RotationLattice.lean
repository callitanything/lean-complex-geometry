module

public import ComplexGeometry.Algebra.Lattice.Rotation.EllipticRotation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A planar lattice invariant under a nonreal rotation
-/

public section

namespace ComplexGeometry

private theorem small_remainder {c : ℂ} (hu : ‖c‖ = 1) (hi : c.im ≠ 0)
    {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
    ‖(x : ℂ) + (y : ℂ) * c‖ < 1 := by
  have hc : c.re ^ 2 + c.im ^ 2 = 1 := by
    have hh := Complex.sq_norm c
    rw [hu] at hh
    simpa [Complex.normSq_apply, pow_two] using hh.symm
  have hcabs : |c.re| < 1 := by
    have hi2 : 0 < c.im ^ 2 := sq_pos_of_ne_zero hi
    have hh : c.re ^ 2 < 1 := by nlinarith
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (c.re + 1), sq_nonneg (c.re - 1)]
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (x + 1 / 2), sq_nonneg (x - 1 / 2)]
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (y + 1 / 2), sq_nonneg (y - 1 / 2)]
  have hxy : |x * y| ≤ 1 / 4 := by
    rw [abs_mul]
    nlinarith [abs_nonneg x, abs_nonneg y, mul_nonneg (show 0 ≤ 1 / 2 - |x| by linarith)
      (show 0 ≤ 1 / 2 - |y| by linarith)]
  have hcross : c.re * (x * y) ≤ |c.re| * |x * y| := by
    simpa [abs_mul] using le_abs_self (c.re * (x * y))
  have hcross' : c.re * (x * y) ≤ |c.re| / 4 :=
    hcross.trans (by nlinarith [mul_nonneg (abs_nonneg c.re) (show 0 ≤ 1 / 4 - |x*y| by linarith)])
  have hnorm : Complex.normSq ((x : ℂ) + (y : ℂ) * c) < 1 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, zero_add, add_zero]
    nlinarith
  have hnorm' := Complex.sq_norm ((x : ℂ) + (y : ℂ) * c)
  nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * c)]

private theorem exists_shortest_lattice (F : Submodule ℤ ℂ) [DiscreteTopology F]
    [IsZLattice ℝ F] : ∃ a ∈ F, a ≠ 0 ∧ ∀ z ∈ F, z ≠ 0 → ‖a‖ ≤ ‖z‖ := by
  classical
  let : Module.Free ℤ F := ZLattice.module_free ℝ F
  let : Module.Finite ℤ F := ZLattice.module_finite ℝ F
  let b := Module.finBasisOfFinrankEq ℤ F
    (show Module.finrank ℤ F = 2 by rw [ZLattice.rank ℝ F, Complex.finrank_real_complex])
  let a₀ : F := b 0
  have ha₀ : a₀ ≠ 0 := b.ne_zero 0
  let S : Set F := {v | v ≠ 0 ∧ ‖v.val‖ ≤ ‖a₀.val‖}
  have hf : S.Finite := by
    have hc : IsClosed (F : Set ℂ) := F.toAddSubgroup.isClosed_of_discreteTopology
    have hf' : {v : F | v.val ∈ Metric.closedBall 0 ‖a₀.val‖}.Finite :=
      (hc.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall 0 _)).finite_of_discrete
    apply hf'.subset
    intro v hv
    simpa [Metric.mem_closedBall, dist_zero_right] using hv.2
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S (fun v : F ↦ ‖v.val‖) hf
    ⟨a₀, ha₀, le_rfl⟩
  refine ⟨a.val, a.property, ?_, ?_⟩
  · exact fun h ↦ ha.1 (Subtype.ext h)
  · intro z hz hz0
    by_cases hz' : ‖z‖ ≤ ‖a₀.val‖
    · exact hmin ⟨z, hz⟩ ⟨fun h ↦ hz0 (congrArg Subtype.val h), hz'⟩
    · exact le_trans ha.2 (le_of_not_ge hz')

theorem exists_homothety_of_rotation (F : Submodule ℤ ℂ) [DiscreteTopology F]
    [IsZLattice ℝ F] {c : ℂ} (hu : ‖c‖ = 1) (hi : c.im ≠ 0)
    (h : ∀ w ∈ F, c * w ∈ F) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ z : ℂ, z ∈ F ↔ ∃ k l : ℤ, z = a * (k + l * c) := by
  classical
  obtain ⟨a, ha, ha0, hmin⟩ := exists_shortest_lattice F
  have hac : c * a ∈ F := h a ha
  have hcomb (k l : ℤ) : a * (k + l * c) ∈ F := by
    have hk := F.smul_mem k ha
    have hl := F.smul_mem l hac
    have hh := F.add_mem hk hl
    simpa [zsmul_eq_mul, mul_add, mul_comm, mul_left_comm, mul_assoc] using hh
  refine ⟨a, ha0, fun z ↦ ?_⟩
  constructor
  · intro hz
    let w := z / a
    let Y : ℝ := w.im / c.im
    let X : ℝ := w.re - Y * c.re
    let k : ℤ := round X
    let l : ℤ := round Y
    have hw : w = (X : ℂ) + (Y : ℂ) * c := by
      apply Complex.ext
      · simp [X]
      · simp [Y, hi]
    have hwz : z = a * w := by dsimp [w]; field_simp
    have hsmall : ‖((X - (k : ℝ) : ℝ) : ℂ) + ((Y - (l : ℝ) : ℝ) : ℂ) * c‖ < 1 :=
      small_remainder hu hi (abs_sub_round X) (abs_sub_round Y)
    have heq : z - a * (k + l * c) =
        a * (((X - (k : ℝ) : ℝ) : ℂ) + ((Y - (l : ℝ) : ℝ) : ℂ) * c) := by
      rw [hwz, hw]
      push_cast
      ring
    have hshort : ‖z - a * (k + l * c)‖ < ‖a‖ := by
      rw [heq, norm_mul]
      nlinarith [norm_pos_iff.mpr ha0]
    have hmem : z - a * (k + l * c) ∈ F := F.sub_mem hz (hcomb k l)
    have hzero : z - a * (k + l * c) = 0 := by
      by_contra hn
      have := hmin _ hmem hn
      linarith
    exact ⟨k, l, sub_eq_zero.mp hzero⟩
  · rintro ⟨k, l, rfl⟩
    exact hcomb k l

end ComplexGeometry
