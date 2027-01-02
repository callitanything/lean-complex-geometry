module

public import ComplexGeometry.Surface.Inoue.TypeM.Data
import ComplexGeometry.Surface.Inoue.LevelCompact
public import ComplexGeometry.Surface.Inoue.Upper.Quotient
import ComplexGeometry.Topology.Lattice.LatticeCoordinates
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Compact quotients for the translation family of Inoue surfaces
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.InoueMData

open InouePlane UpperAffine

variable (d : InoueMData)

def levelEquiv : Multiplicative d.L ≃* d.extension.level :=
  MulEquiv.ofBijective d.translation.rangeRestrict
    ⟨fun _ _ he ↦ d.translation_injective (congrArg Subtype.val he),
      d.translation.rangeRestrict_surjective⟩

def position (x : InouePlane) : ℝ × ℂ := (x.val.1.re, x.val.2)

@[fun_prop] theorem continuous_position : Continuous position := by unfold position; fun_prop

theorem position_smul (g : d.extension.level) (x : InouePlane) :
    position (g • x) = position x + (d.levelEquiv.symm g).toAdd.val := by
  obtain ⟨l, rfl⟩ := d.levelEquiv.surjective g
  rw [d.levelEquiv.symm_apply_apply]
  change position (d.translation l • x) = _
  simp [position, val_smul, translation, shift, affine, AffineFiberMap.apply]
  rfl

instance free : IsCancelSMul d.extension.level InouePlane := by
  constructor
  intro g h x he
  apply d.levelEquiv.symm.injective
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  have hi := congrArg position he
  rw [d.position_smul, d.position_smul] at hi
  exact add_left_cancel hi

instance proper : ProperlyDiscontinuousSMul d.extension.level InouePlane := by
  apply properlyDiscontinuousSMul_of_displacement d.L (fun g ↦ (d.levelEquiv.symm g).toAdd)
    (Multiplicative.toAdd.injective.comp d.levelEquiv.symm.injective)
    (fun z ↦ position z.2 - position z.1) (by fun_prop)
  intro g x
  rw [d.position_smul, add_sub_cancel_left]

abbrev Surface := d.extension.Surface

abbrev proj : InouePlane → d.Surface := d.extension.proj

instance compact : CompactSpace d.Surface := by
  obtain ⟨C, hc, hs⟩ := exists_compact_lattice_representatives d.L
  apply d.extension.compact_of_coordinates position
    (fun z ↦ ((z.2.1 : ℂ) + z.1 * Complex.I, z.2.2)) (by fun_prop) _ _ hc
  · intro x
    obtain ⟨l, hl⟩ := hs (position x)
    let g := d.levelEquiv (.ofAdd l)
    refine ⟨g, g.property, ?_⟩
    change position (g • x) ∈ C
    rwa [d.position_smul, show d.levelEquiv.symm g = _ from d.levelEquiv.symm_apply_apply _]
  · intro z
    simp
  intro x
  simp [height, position]

theorem surface : IsCompactComplexSurface (ℂ × ℂ) d.Surface := d.extension.surface

theorem cover : HasExpandingCover (ℂ × ℂ) d.Surface := d.extension.hasExpandingCover

theorem quotient : IsQuotientCoveringMap d.proj d.extension.group := d.extension.quotient

end ComplexGeometry.InoueMData
