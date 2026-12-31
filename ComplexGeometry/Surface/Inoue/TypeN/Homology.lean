module

public import ComplexGeometry.Algebra.Lattice.Shear.ShearRelations
public import ComplexGeometry.Surface.Inoue.Upper.Abelianization
public import ComplexGeometry.Surface.Inoue.TypeN.Quotient
public import ComplexGeometry.Topology.Betti.BettiTorsion

/-!
# Integral first homology of the two shear families
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry.InoueNMatrix

open ShearLattice

variable (d : InoueNMatrix)

def abLevel : d.lattice.group →* Group.Abelianization d.extension.group := d.extension.ab

def periodAb : Coordinates →ₗ[ℤ] Additive (Group.Abelianization d.extension.group) :=
  (AddMonoidHom.mk' (fun x : Coordinates ↦ Additive.ofMul
    (d.abLevel (d.lattice.period x.1 x.2))) (by
      intro x y
      apply Additive.toMul.injective
      change d.abLevel (d.lattice.period (x.1 + y.1) (x.2 + y.2)) =
        d.abLevel (d.lattice.period x.1 x.2) * d.abLevel (d.lattice.period y.1 y.2)
      simp only [d.lattice.normal_form, Pi.add_apply, map_mul, map_zpow, zpow_add]
      ac_rfl)).toIntLinearMap

theorem relations_le : d.relations ≤ LinearMap.ker d.periodAb := by
  apply Submodule.span_le.mpr
  rintro x (rfl|rfl|⟨i, rfl⟩)
  · change d.abLevel (d.lattice.period 0 d.r) = 1
    rw [← d.lattice.center_zpow, show d.r = d.lattice.r from rfl,
      ← d.lattice.commutator_generators, map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  · change d.periodAb (0, d.N.det - 1) = 0
    rw [show ((0, d.N.det - 1) : Coordinates) =
        (0, d.N.det) - (0, 1) by simp, map_sub, sub_eq_zero]
    change d.abLevel (d.lattice.period 0 d.N.det) = d.abLevel d.lattice.center
    rw [← d.lattice.center_zpow]
    exact (d.extension.ab_eq_of_step (x := d.lattice.center)
      (y := d.lattice.center ^ d.N.det) d.step_center).symm
  change (d.N i - axis i 1, d.p i) ∈ LinearMap.ker d.periodAb
  rw [LinearMap.mem_ker, show ((d.N i - axis i 1, d.p i) : Coordinates) =
    (d.N i, d.p i) - (axis i 1, 0) by simp, map_sub, sub_eq_zero]
  exact (d.extension.ab_eq_of_step (x := d.lattice.generator i)
    (y := d.lattice.period (d.N i) (d.p i)) (d.step_generator i)).symm

theorem periodMap_ker : d.periodMap.ker ≤ d.extension.ab.ker := by
  intro g h
  obtain ⟨l, k, rfl⟩ := d.lattice.exists_period g
  rw [MonoidHom.mem_ker, d.periodMap_apply] at h
  have he : d.q (l, k) = 0 := congrArg Multiplicative.toAdd h
  exact d.relations_le ((d.q_zero _).mp he)

theorem firstHomology_of_quotient {Y : Type*} [TopologicalSpace Y] {p : InouePlane → Y}
    (hc : IsQuotientCoveringMap p d.extension.group) :
    Nonempty (FirstHomology Y ≃+ ℤ × d.Coinvariants) := by
  apply d.extension.firstHomology_of_periods hc d.periodMap d.periodMap_surjective _ d.periodMap_ker
  intro x
  obtain ⟨l, k, rfl⟩ := d.lattice.exists_period x
  exact ⟨d.transform l k, d.periodMap_transform l k, mul_inv_eq_iff_eq_mul.mp (d.conj_period l k)⟩

theorem firstHomology : Nonempty (FirstHomology d.Surface ≃+ ℤ × d.Coinvariants) :=
  d.firstHomology_of_quotient d.extension.quotient

instance finite_coinvariants : Finite d.Coinvariants := by
  obtain ⟨e⟩ := d.firstHomology
  apply finite_summand_of_bettiNumber e
  rw [Module.finrank_self, Nat.cast_one]
  exact d.firstBettiNumber_eq_one

end ComplexGeometry.InoueNMatrix
