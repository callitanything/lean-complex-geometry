module

public import ComplexGeometry.Algebra.Lattice.Complex.LatticeIndex
public import ComplexGeometry.Algebra.Lattice.Rotation.RotationIndex
public import ComplexGeometry.Algebra.Lattice.Rotation.DerivedPeriods
public import ComplexGeometry.Surface.Bielliptic.Classification.ProductQuotient

/-!
# Index of the vertical commutator lattice
-/

@[expose] public noncomputable section

namespace ComplexGeometry.BiellipticData

variable {n m : ℕ} (d : BiellipticData n m)

/-- The vertical lattice modulo all commutator periods. -/
abbrev Coinvariants := d.fibre ⧸ d.derivedPeriods

theorem card_mul_order : m * Nat.card d.Coinvariants = rotationIndex n := by
  rw [Coinvariants, ← AddSubgroup.index_eq_card, d.derived_index]
  have hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
    have ht := d.admissible
    unfold BiellipticType at ht
    omega
  have hh := index_mul_lattice d.fibre d.difference
    (sub_ne_zero.mpr (d.primitive.ne_one d.nontrivial)) d.difference_val
  rw [norm_sq_rotation_sub_one d.primitive hn] at hh
  exact_mod_cast hh

theorem card_positive : 0 < Nat.card d.Coinvariants := by
  have hh : 0 < rotationIndex n := by
    have ht := d.admissible
    unfold BiellipticType at ht
    unfold rotationIndex
    split_ifs <;> omega
  rw [← d.card_mul_order] at hh
  exact Nat.pos_of_ne_zero (fun h ↦ by rw [h, mul_zero] at hh; exact (lt_irrefl _ hh))

theorem finite_coinvariants : Finite d.Coinvariants := Nat.finite_of_card_ne_zero d.card_positive.ne'

theorem two_smul_of_two (hn : n = 2) (x : d.Coinvariants) : 2 • x = 0 := by
  have hc : d.c = -1 := by
    subst n
    have hh := d.primitive.pow_eq_one
    exact (sq_eq_one_iff.mp hh).resolve_left (d.primitive.ne_one d.nontrivial)
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective d.derivedPeriods x
  rw [← map_nsmul, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
  have he : (2 : ℕ) • u = -(d.difference u) := by
    apply Subtype.ext
    rw [two_smul, Submodule.coe_add, Submodule.coe_neg, d.difference_val, hc]
    ring
  rw [he]
  exact d.derivedPeriods.neg_mem (d.difference_mem _)

end ComplexGeometry.BiellipticData
