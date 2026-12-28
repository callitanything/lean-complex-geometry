module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.UpperAffine
public import Mathlib.GroupTheory.Solvable

/-!
# Diagonal characters of the triangular group
-/

@[expose] public noncomputable section

namespace ComplexGeometry.UpperAffine

def dilation : UpperAffine →* ℝ := ⟨⟨a, rfl⟩, fun _ _ ↦ rfl⟩

def rotation : UpperAffine →* ℂ := ⟨⟨r, rfl⟩, fun _ _ ↦ rfl⟩

@[simp] theorem pow_a (g : UpperAffine) (n : ℕ) : (g ^ n).a = g.a ^ n := map_pow dilation g n
@[simp] theorem pow_r (g : UpperAffine) (n : ℕ) : (g ^ n).r = g.r ^ n := map_pow rotation g n

def diagonal : UpperAffine →* ℝˣ × ℂˣ := dilation.toHomUnits.prod rotation.toHomUnits

theorem mem_diagonal_ker (g : UpperAffine) : g ∈ diagonal.ker ↔ g.a = 1 ∧ g.r = 1 := by
  rw [MonoidHom.mem_ker, Prod.ext_iff, Units.ext_iff, Units.ext_iff]
  rfl

def displacement : diagonal.ker →* Multiplicative (ℝ × ℂ) where
  toFun g := .ofAdd (g.val.b, g.val.s)
  map_one' := rfl
  map_mul' g h := by
    obtain ⟨ha, hr⟩ := (mem_diagonal_ker g).mp g.property
    have hh := ((mem_diagonal_ker h).mp h.property).1
    change Multiplicative.ofAdd ((g.val * h.val).b, (g.val * h.val).s) =
      Multiplicative.ofAdd (g.val.b + h.val.b, g.val.s + h.val.s)
    simp [ha, hr, hh, add_comm]

def vertical : Multiplicative ℂ →* diagonal.ker where
  toFun z := ⟨shift 0 0 z.toAdd, (mem_diagonal_ker _).mpr ⟨rfl, rfl⟩⟩
  map_one' := rfl
  map_mul' g h := by
    apply Subtype.ext
    change shift 0 0 (g.toAdd + h.toAdd) = shift 0 0 g.toAdd * shift 0 0 h.toAdd
    apply UpperAffine.ext <;> simp [shift, add_comm]

theorem ker_displacement : displacement.ker = vertical.range := by
  ext g
  constructor
  · intro h
    have he : (g.val.b, g.val.s) = (0, 0) := congrArg Multiplicative.toAdd
      (MonoidHom.mem_ker.mp h)
    obtain ⟨hb, hs⟩ := Prod.mk.inj he
    obtain ⟨ha, hr⟩ := (mem_diagonal_ker g).mp g.property
    refine ⟨.ofAdd g.val.t, Subtype.ext ?_⟩
    exact UpperAffine.ext ha.symm hb.symm hr.symm hs.symm rfl
  rintro ⟨z, rfl⟩
  rfl

instance : Group.IsSolvable UpperAffine := by
  have : Group.IsSolvable diagonal.ker :=
    Group.isSolvable_of_ker_le_range vertical displacement ker_displacement.le
  exact Group.isSolvable_of_ker_le_range diagonal.ker.subtype diagonal
    (Subgroup.range_subtype _).ge

/-- The square norm of the complex determinant scales as the given
power of the imaginary part of the first coordinate. -/
def volumeGroup (k : ℕ) : Subgroup UpperAffine where
  carrier := {g | ‖det g‖ ^ 2 = g.a ^ k}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, norm_mul, mul_pow, hg, hh, mul_a, mul_pow]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at *
    have hi : det g⁻¹ = (det g)⁻¹ := by simp [det, mul_comm]
    rw [hi, norm_inv, inv_pow, hg, inv_a, inv_pow]

theorem shift_mem_volumeGroup (k : ℕ) (b : ℝ) (s t : ℂ) : shift b s t ∈ volumeGroup k := by
  change ‖det (shift b s t)‖ ^ 2 = (1 : ℝ) ^ k
  simp [det_shift]

end ComplexGeometry.UpperAffine
