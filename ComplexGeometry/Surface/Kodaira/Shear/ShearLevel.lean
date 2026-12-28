module

public import ComplexGeometry.Algebra.Lattice.Shear.ShearGenerators
public import ComplexGeometry.Surface.Inoue.LevelCompact
public import ComplexGeometry.Topology.GroupAction.Proper.IntegerDisplacement

/-!
# Displacements for shear groups on the upper half-plane times the line

Dividing the imaginary part of the second coordinate by the height removes
the height factor from the action of the two noncentral generators.
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.ShearLattice

open InouePlane UpperAffine

variable (d : ShearLattice)

def position (x : InouePlane) := d.coords x.val.1.re (x.val.2.im / height x)

@[fun_prop] theorem continuous_position : Continuous d.position := by
  have h : Continuous (fun x : InouePlane ↦ x.val.2.im / height x) :=
    Continuous.div (by fun_prop) continuous_height (fun x ↦ (height_pos x).ne')
  apply continuous_pi
  intro i
  fin_cases i <;> simp [position, coords] <;> fun_prop

theorem coords_add (x y z t : ℝ) :
    d.coords (x + z) (y + t) = d.coords x y + d.coords z t := by
  funext i
  fin_cases i <;> simp [coords] <;> ring

theorem position_period (l : Fin 2 → ℤ) (k : ℤ) (x : InouePlane) :
    d.position (d.period l k • x) = d.position x + cast l := by
  change d.position (d.element l k • x) = _
  have hs : (d.element l k • x).val.2.im / height (d.element l k • x) =
      x.val.2.im / height x + d.slope (cast l) := by
    rw [height_smul, val_smul]
    simp [element, shift, affine, AffineFibreMap.apply, height, add_div]
    exact mul_div_cancel_right₀ _ (height_pos x).ne'
  unfold position
  rw [hs, val_smul]
  have hb : ((d.element l k).affine.apply x.val).1.re = x.val.1.re + d.base (cast l) := by
    simp [element, shift, affine, AffineFibreMap.apply]
  rw [hb, d.coords_add, d.coords_apply]

theorem central_period_re (l : Fin 2 → ℤ) (k : ℤ) (x : InouePlane) :
    (d.period l k • x).val.2.re =
      x.val.2.re + d.slope (cast l) * x.val.1.re + (d.offset (cast l) + k * d.D) := by
  change (d.element l k • x).val.2.re = _
  simp [val_smul, element, shift, affine, AffineFibreMap.apply, add_assoc]

def code (g : d.group) : Fin 3 → ℤ := ![d.index g 0, d.index g 1, d.central g]

theorem injective_code : Injective d.code := by
  intro g h he
  have hi : d.index g = d.index h := by
    funext i
    fin_cases i
    · exact congrFun he 0
    exact congrFun he 1
  have hc : d.central g = d.central h := congrFun he 2
  exact (d.period_index g).symm.trans (by rw [hi, hc, d.period_index])

def recover (i : Fin 3) (z : InouePlane × InouePlane) : ℝ :=
  let l := d.position z.2 - d.position z.1
  ![l 0, l 1, (z.2.val.2.re - z.1.val.2.re - d.slope l * z.1.val.1.re - d.offset l) / d.D] i

theorem continuous_recover (i : Fin 3) : Continuous (d.recover i) := by
  unfold recover
  fin_cases i <;> simp [slope, offset, quadratic] <;> fun_prop

theorem recover_smul (g : d.group) (x : InouePlane) (i : Fin 3) :
    d.recover i (x, g • x) = d.code g i := by
  obtain ⟨l, k, rfl⟩ := d.exists_period g
  fin_cases i <;> simp [recover, d.position_period, d.central_period_re, code, cast]
  apply (div_eq_iff d.nz).mpr
  ring

instance free : IsCancelSMul d.group InouePlane := by
  constructor
  intro g h x he
  apply d.injective_code
  funext i
  apply Int.cast_injective (α := ℝ)
  rw [← d.recover_smul g x, ← d.recover_smul h x, he]

instance proper : ProperlyDiscontinuousSMul d.group InouePlane :=
  properlyDiscontinuousSMul_of_integer_displacement d.code d.injective_code d.recover
    d.continuous_recover d.recover_smul

end ComplexGeometry.ShearLattice
