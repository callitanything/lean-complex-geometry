module

public import ComplexGeometry.Surface.Inoue.Upper.Abelianization
import ComplexGeometry.Surface.Inoue.TypeM.Betti
import ComplexGeometry.Topology.Betti.BettiTorsion
public import Mathlib.LinearAlgebra.Quotient.Basic
public import ComplexGeometry.Surface.Inoue.TypeM.Quotient
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Integral first homology of the translation family
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry.InoueMData

variable (d : InoueMData)

def difference : d.L →ₗ[ℤ] d.L := (d.action - AddMonoidHom.id d.L).toIntLinearMap

abbrev Coinvariants := d.L ⧸ d.difference.range

def periodMap : d.extension.level →* Multiplicative d.Coinvariants :=
  (d.difference.range.mkQ.toAddMonoidHom.toMultiplicative).comp d.levelEquiv.symm.toMonoidHom

theorem periodMap_apply (l : d.L) :
    d.periodMap (d.levelEquiv (.ofAdd l)) = .ofAdd (d.difference.range.mkQ l) := by
  rw [periodMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  rfl

theorem periodMap_surjective : Surjective d.periodMap := by
  intro x
  obtain ⟨l, h⟩ := d.difference.range.mkQ_surjective x.toAdd
  exact ⟨_, (d.periodMap_apply l).trans (congrArg Multiplicative.ofAdd h)⟩

theorem periodMap_action (l : d.L) :
    d.periodMap (d.levelEquiv (.ofAdd (d.action l))) = d.periodMap (d.levelEquiv (.ofAdd l)) := by
  rw [d.periodMap_apply, d.periodMap_apply]
  apply congrArg
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨l, rfl⟩

theorem periodMap_ker : d.periodMap.ker ≤ d.extension.ab.ker := by
  intro g hg
  obtain ⟨l, rfl⟩ := d.levelEquiv.surjective g
  have hg' : d.periodMap (d.levelEquiv (.ofAdd l.toAdd)) = 1 := hg
  rw [d.periodMap_apply] at hg'
  have hk : d.difference.range.mkQ l.toAdd = 0 := congrArg Multiplicative.toAdd hg'
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero d.difference.range).mp hk
  have he : l = .ofAdd (d.action x) * (.ofAdd x)⁻¹ := by
    apply Multiplicative.ext
    change l.toAdd = d.action x + -x
    rw [← sub_eq_add_neg]
    exact hx.symm
  have hh := d.extension.ab_eq_of_step (x := d.levelEquiv (.ofAdd x))
    (y := d.levelEquiv (.ofAdd (d.action x))) (d.conjugation x)
  rw [MonoidHom.mem_ker, he, map_mul, map_inv, map_mul, map_inv, hh, mul_inv_cancel]

theorem firstHomology_of_quotient {Y : Type*} [TopologicalSpace Y] {p : InouePlane → Y}
    (hc : IsQuotientCoveringMap p d.extension.group) :
    Nonempty (FirstHomology Y ≃+ ℤ × d.Coinvariants) := by
  apply d.extension.firstHomology_of_periods hc d.periodMap d.periodMap_surjective _ d.periodMap_ker
  intro g
  obtain ⟨l, rfl⟩ := d.levelEquiv.surjective g
  exact ⟨_, d.periodMap_action l.toAdd, d.conjugation l.toAdd⟩

theorem firstHomology : Nonempty (FirstHomology d.Surface ≃+ ℤ × d.Coinvariants) :=
  d.firstHomology_of_quotient d.quotient

instance finite_coinvariants : Finite d.Coinvariants := by
  let := ZLattice.module_finite ℝ d.L
  obtain ⟨e⟩ := d.firstHomology
  apply finite_summand_of_bettiNumber e
  rw [Module.finrank_self, Nat.cast_one]
  exact d.firstBettiNumber_eq_one

end ComplexGeometry.InoueMData
