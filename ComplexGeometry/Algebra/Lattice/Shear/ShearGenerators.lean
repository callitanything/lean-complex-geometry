module

public import ComplexGeometry.Algebra.Lattice.Shear.ShearCoordinates

/-!
# Generators and central commutator of a shear lattice
-/

@[expose] public noncomputable section

open Function
open scoped commutatorElement

namespace ComplexGeometry.ShearLattice

variable (d : ShearLattice)

def axis (i : Fin 2) (a : ℤ) : Fin 2 → ℤ := Pi.single i a

def generator (i : Fin 2) := d.period (axis i 1) 0

def centre := d.period 0 1

theorem period_one : d.period 0 0 = 1 := Subtype.ext d.one

theorem generator_zpow (i : Fin 2) (a : ℤ) : d.generator i ^ a = d.period (axis i a) 0 := by
  let f : Multiplicative ℤ →* d.group :=
    { toFun := fun n ↦ d.period (axis i n.toAdd) 0
      map_one' := by simpa [axis] using d.period_one
      map_mul' := by
        intro m n
        rw [d.mul_period]
        congr 1
        · funext j
          simp [axis, Pi.single_apply]
          split <;> simp
        · fin_cases i <;> simp [axis] }
  have h := map_zpow f (.ofAdd 1) a
  change d.period (axis i _) 0 = d.generator i ^ a at h
  simpa using h.symm

theorem centre_zpow (a : ℤ) : d.centre ^ a = d.period 0 a := by
  let f : Multiplicative ℤ →* d.group :=
    { toFun := fun n ↦ d.period 0 n.toAdd
      map_one' := d.period_one
      map_mul' := by intro m n; simp [d.mul_period] }
  have h := map_zpow f (.ofAdd 1) a
  change d.period 0 _ = d.centre ^ a at h
  simpa using h.symm

theorem normal_form (l : Fin 2 → ℤ) (k : ℤ) :
    d.period l k = d.generator 0 ^ l 0 * d.generator 1 ^ l 1 * d.centre ^ k := by
  rw [d.generator_zpow, d.generator_zpow, d.centre_zpow, d.mul_period, d.mul_period]
  have he : axis 0 (l 0) + axis 1 (l 1) = l := by
    funext i
    fin_cases i <;> simp [axis]
  rw [he]
  simp [axis]

theorem commutator_generators : ⁅d.generator 0, d.generator 1⁆ = d.centre ^ d.r := by
  rw [commutatorElement_def, mul_assoc, ← mul_inv_rev, mul_inv_eq_iff_eq_mul,
    d.centre_zpow, generator, generator, d.mul_period, d.mul_period, d.mul_period]
  simp [axis, add_comm]

theorem powers_in_commutator (g : d.group) (hg : g ∈ d.displacement.ker) :
    ∃ n : ℕ, 0 < n ∧ g ^ n ∈ commutator d.group := by
  have he : d.index g = 0 := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hg)
  have hh : d.centre ^ d.r ∈ commutator d.group := by
    rw [← d.commutator_generators]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hc : d.centre ^ d.r.natAbs ∈ commutator d.group := by
    rw [← zpow_natCast, Int.natCast_natAbs]
    rcases le_total 0 d.r with h|h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h, zpow_neg]
    exact (commutator d.group).inv_mem hh
  refine ⟨d.r.natAbs, Int.natAbs_pos.mpr d.twist, ?_⟩
  have hg' : g = d.centre ^ d.central g := by
    rw [d.centre_zpow, ← he]
    exact (d.period_index g).symm
  rw [hg', ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  exact (commutator d.group).zpow_mem hc _

end ComplexGeometry.ShearLattice
