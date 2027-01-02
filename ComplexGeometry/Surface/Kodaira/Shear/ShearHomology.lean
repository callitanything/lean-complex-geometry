module

public import ComplexGeometry.Surface.Kodaira.Shear.ShearQuotient
import ComplexGeometry.Algebra.GroupExtension.Central.SplitAbelianization
import ComplexGeometry.Algebra.GroupExtension.Central.TwoGenerators
import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The commutator lattice of a shear quotient
-/

@[expose] public noncomputable section

open Function Module
open scoped commutatorElement

namespace ComplexGeometry.ShearPeriods

variable (d : ShearPeriods)

def horizontal : d.Shift →* Multiplicative d.base where
  toFun g := .ofAdd g.u
  map_one' := rfl
  map_mul' _ _ := rfl

def vertical : Multiplicative d.fiber →* d.Shift where
  toFun z := ⟨0, z.toAdd⟩
  map_one' := rfl
  map_mul' z w := by
    apply Shift.ext
    · exact (add_zero _).symm
    · change z.toAdd + w.toAdd = z.toAdd + w.toAdd + d.cross 0 0
      apply Subtype.ext
      simp [cross]

theorem vertical_injective : Injective d.vertical := fun _ _ h ↦ Multiplicative.ext (congrArg Shift.v h)

theorem horizontal_surjective : Surjective d.horizontal := fun z ↦ ⟨⟨z.toAdd, 0⟩, rfl⟩

theorem ker_horizontal : d.horizontal.ker = d.vertical.range := by
  ext g
  constructor
  · intro hg
    exact ⟨.ofAdd g.v, Shift.ext (show g.u = 0 from congrArg Multiplicative.toAdd
      (show d.horizontal g = 1 from hg)).symm rfl⟩
  · rintro ⟨z, rfl⟩
    rfl

theorem central_horizontal : d.horizontal.ker ≤ Subgroup.center d.Shift := by
  rw [d.ker_horizontal]
  rintro _ ⟨v, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Shift.ext <;> apply Subtype.ext <;> simp [vertical, cross, add_comm]

theorem commutator_formula (g h : d.Shift) :
    ⁅g, h⁆ = d.vertical (.ofAdd (d.cross g.u h.u - d.cross h.u g.u)) := by
  rw [commutatorElement_def]
  apply Shift.ext <;> apply Subtype.ext <;> simp [vertical, cross]
  ring

theorem commutator_period (x y : d.base)
    (h : ∀ z : d.base, ∃ a b : ℤ, z = a • x + b • y) :
    commutator d.Shift =
      Subgroup.zpowers (d.vertical (.ofAdd (d.cross x y - d.cross y x))) := by
  let g : d.Shift := ⟨x, 0⟩
  let k : d.Shift := ⟨y, 0⟩
  have ht : ∀ z : Multiplicative d.base, ∃ a b : ℤ,
      z = d.horizontal g ^ a * d.horizontal k ^ b := by
    intro z
    obtain ⟨a, b, hab⟩ := h z.toAdd
    exact ⟨a, b, Multiplicative.ext (by rw [toAdd_mul, toAdd_zpow, toAdd_zpow]; exact hab)⟩
  rw [commutator_eq_zpowers_of_central_kernel d.horizontal d.central_horizontal g k ht,
    commutator_formula]

theorem firstHomology (x y : d.base) (h : ∀ z : d.base, ∃ a b : ℤ, z = a • x + b • y) :
    Nonempty (FirstHomology d.Surface ≃+
      d.base × (d.fiber ⧸ AddSubgroup.zmultiples (d.cross x y - d.cross y x))) := by
  obtain ⟨e⟩ := d.fundamentalGroup (d.proj 0)
  obtain ⟨a⟩ := split_abelianization_of_period d.vertical d.vertical_injective d.horizontal
    d.horizontal_surjective d.ker_horizontal _ (d.commutator_period x y h)
  exact ⟨((firstHomologyEquivAbelianization (d.proj 0)).trans e.abelianizationCongr.toAdditive).trans a⟩

end ComplexGeometry.ShearPeriods
