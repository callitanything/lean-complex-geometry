module

public import ComplexGeometry.Surface.Kodaira.Shear.ShearLevel
public import ComplexGeometry.Surface.Inoue.Upper.Quotient
import ComplexGeometry.Surface.Inoue.LevelCompact

/-!
# A compact set of representatives for an expanding extension of a shear lattice
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.ShearLattice

open InouePlane

variable (d : ShearLattice)

def levelPoint (x : InouePlane) : (Fin 2 → ℝ) × ℝ :=
  (d.position x, x.val.2.re / d.D)

def recoverPoint (z : ℝ × (Fin 2 → ℝ) × ℝ) : ℂ × ℂ :=
  (d.base z.2.1 + z.1 * Complex.I, (z.2.2 * d.D : ℝ) + ↑(d.slope z.2.1 * z.1) * Complex.I)

@[fun_prop] theorem continuous_recoverPoint : Continuous d.recoverPoint := by
  unfold recoverPoint base slope
  fun_prop

theorem recoverPoint_height (z : ℝ × (Fin 2 → ℝ) × ℝ) : (d.recoverPoint z).1.im = z.1 := by
  simp [recoverPoint]

theorem recoverPoint_levelPoint (x : InouePlane) : d.recoverPoint (height x, d.levelPoint x) = x.val := by
  simp [recoverPoint, levelPoint, position, d.base_coords, d.slope_coords,
    div_mul_cancel₀ _ d.nz, div_mul_cancel₀ _ (height_pos x).ne']
  simp [height]

theorem exists_in_box (x : InouePlane) :
    ∃ l ∈ d.group, d.levelPoint (l • x) ∈ (Icc (0 : Fin 2 → ℝ) 1 ×ˢ Icc 0 1) := by
  let j : Fin 2 → ℤ := fun i ↦ -⌊d.position x i⌋
  let y : InouePlane := d.period j 0 • x
  let k : ℤ := -⌊y.val.2.re / d.D⌋
  let g := d.period 0 k * d.period j 0
  refine ⟨g.val, g.property, ?_⟩
  change d.levelPoint (g • x) ∈ _
  rw [show g = d.period 0 k * d.period j 0 from rfl, mul_smul]
  have h (i : Fin 2) : d.position (d.period 0 k • y) i = Int.fract (d.position x i) := by
    rw [d.position_period, show y = d.period j 0 • x from rfl, d.position_period]
    simp [cast, j, Int.fract, sub_eq_add_neg]
  refine ⟨⟨fun i ↦ (Int.fract_nonneg _).trans_eq (h i).symm,
    fun i ↦ (h i).trans_le (Int.fract_lt_one _).le⟩, ?_⟩
  change (d.period 0 k • y).val.2.re / d.D ∈ Icc (0 : ℝ) 1
  rw [d.central_period_re]
  simp [cast, slope, offset, quadratic, add_div, mul_div_cancel_right₀ _ d.nz]
  rw [show (k : ℝ) = -(⌊y.val.2.re / d.D⌋ : ℝ) by simp [k], ← sub_eq_add_neg, ← Int.fract]
  exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem compact (q : UpperExtension) (h : q.level = d.group) : CompactSpace q.Surface := by
  apply q.compact_of_coordinates d.levelPoint d.recoverPoint d.continuous_recoverPoint
    d.recoverPoint_height d.recoverPoint_levelPoint (isCompact_Icc.prod isCompact_Icc)
  rw [h]
  exact d.exists_in_box

end ComplexGeometry.ShearLattice
