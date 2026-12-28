module

public import ComplexGeometry.Algebra.Lattice.Shear.ShearLattice

/-!
# The two real displacement coordinates and the central integer
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry.ShearLattice

variable (d : ShearLattice)

theorem area_ne : d.v 0 * d.u 1 - d.v 1 * d.u 0 ≠ 0 := by
  rw [d.area]
  exact mul_ne_zero (by exact_mod_cast d.twist) d.nz

def coords (x y : ℝ) : Fin 2 → ℝ :=
  ![(d.u 1 * y - d.v 1 * x) / (d.v 0 * d.u 1 - d.v 1 * d.u 0),
    (d.v 0 * x - d.u 0 * y) / (d.v 0 * d.u 1 - d.v 1 * d.u 0)]

theorem coords_apply (l : Fin 2 → ℝ) : d.coords (d.base l) (d.slope l) = l := by
  funext i
  fin_cases i <;> simp [coords, base, slope] <;> apply (div_eq_iff d.area_ne).mpr <;> ring

theorem base_coords (x y : ℝ) : d.base (d.coords x y) = x := by
  simp [coords, base]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff d.area_ne]
  ring

theorem slope_coords (x y : ℝ) : d.slope (d.coords x y) = y := by
  simp [coords, slope]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff d.area_ne]
  ring

theorem injective_cast : Injective cast := by
  intro x y h
  funext i
  exact_mod_cast (show (x i : ℝ) = y i from congrFun h i)

theorem element_injective {l m : Fin 2 → ℤ} {k h : ℤ}
    (he : d.element l k = d.element m h) : l = m ∧ k = h := by
  have hb : d.base (cast l) = d.base (cast m) := congrArg UpperAffine.b he
  have hs : d.slope (cast l) = d.slope (cast m) :=
    Complex.ofReal_injective (congrArg UpperAffine.s he)
  have hl : l = m := by
    apply injective_cast
    rw [← d.coords_apply (cast l), hb, hs, d.coords_apply]
  subst m
  have ht : d.offset (cast l) + k * d.D = d.offset (cast l) + h * d.D :=
    Complex.ofReal_injective (congrArg UpperAffine.t he)
  exact ⟨rfl, by exact_mod_cast mul_right_cancel₀ d.nz (add_left_cancel ht)⟩

def index (g : d.group) : Fin 2 → ℤ := (d.exists_period g).choose

def central (g : d.group) : ℤ := (d.exists_period g).choose_spec.choose

theorem period_index (g : d.group) : d.period (d.index g) (d.central g) = g :=
  (d.exists_period g).choose_spec.choose_spec

@[simp] theorem index_period (l : Fin 2 → ℤ) (k : ℤ) : d.index (d.period l k) = l :=
  (d.element_injective (congrArg Subtype.val (d.period_index (d.period l k)))).1

@[simp] theorem central_period (l : Fin 2 → ℤ) (k : ℤ) : d.central (d.period l k) = k :=
  (d.element_injective (congrArg Subtype.val (d.period_index (d.period l k)))).2

def displacement : d.group →* Multiplicative (Fin 2 → ℤ) where
  toFun g := .ofAdd (d.index g)
  map_one' := by
    rw [← show d.period 0 0 = 1 from Subtype.ext d.one, d.index_period]
    rfl
  map_mul' g h := by
    obtain ⟨l, k, rfl⟩ := d.exists_period g
    obtain ⟨m, j, rfl⟩ := d.exists_period h
    rw [d.mul_period, d.index_period, d.index_period, d.index_period]
    rfl

theorem displacement_surjective : Surjective d.displacement := fun x ↦
  ⟨d.period x.toAdd 0, congrArg Multiplicative.ofAdd (d.index_period x.toAdd 0)⟩

end ComplexGeometry.ShearLattice
