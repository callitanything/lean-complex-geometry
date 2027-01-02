module

public import ComplexGeometry.Surface.EllipticBundle.Character
import ComplexGeometry.Algebra.Character.CharacterOrder
import ComplexGeometry.Algebra.GroupExtension.Central.VirtualNilpotence
import ComplexGeometry.Algebra.Lattice.Complex.NoncyclicLattice
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import ComplexGeometry.Surface.EllipticBundle.Basic
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

/-!
# Fundamental groups of elliptic bundles over elliptic curves

The two lattices give an extension of a free abelian group of rank two
by another such group. The kernel of the linear character is nilpotent.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F]
  {f : Y → EllipticQuotient B} [IsZLattice ℝ F]

namespace EllipticCoordinates

variable (t : EllipticCoordinates E B F f)

omit [T2Space Y] in
theorem linearCharacter_order :
    orderOf t.linearCharacter = 1 ∨ orderOf t.linearCharacter = 2 ∨
    orderOf t.linearCharacter = 3 ∨ orderOf t.linearCharacter = 4 ∨
    orderOf t.linearCharacter = 6 := by
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic t.linearCharacter.range)
  obtain ⟨g, hg⟩ := u.property
  rw [orderOf_character_eq_card_range, ← hu, ← Subgroup.orderOf_coe,
    ← hg, ← orderOf_units, t.linearCharacter_apply]
  exact (t.slope_spec g 0).2.2

theorem nilpotent_ker_linearCharacter : Group.IsNilpotent t.linearCharacter.ker :=
  nilpotent_ker_of_commute t.vertical t.displacement t.linearCharacter t.ker_displacement
    t.commute_vertical_of_mem_ker

theorem virtuallyNilpotent : Group.IsVirtuallyNilpotent (deck t.proj) :=
  ⟨t.linearCharacter.ker, t.nilpotent_ker_linearCharacter,
    Subgroup.finiteIndex_iff.mpr ((Subgroup.index_ker _).trans_ne Nat.card_pos.ne')⟩

theorem solvable : Group.IsSolvable (deck t.proj) :=
  Group.isSolvable_of_ker_le_range t.vertical t.displacement t.ker_displacement.le

theorem not_virtuallyCyclic [IsZLattice ℝ B] : ¬Group.IsVirtuallyCyclic (deck t.proj) := by
  intro hc
  exact not_virtuallyCyclic_lattice B (by rw [Complex.finrank_real_complex])
    (Group.IsVirtuallyCyclic.of_surjective _ t.displacement_surjective)

end EllipticCoordinates

theorem IsHolomorphicFiberBundle.exists_fundamental_extension
    (h : IsHolomorphicFiberBundle E ℂ ℂ (EllipticQuotient F) f) (y : Y) :
    ∃ (i : Multiplicative F →* FundamentalGroup Y y)
      (p : FundamentalGroup Y y →* Multiplicative B),
      Injective i ∧ Surjective p ∧ p.ker = i.range := by
  obtain ⟨t⟩ := h.nonempty_ellipticCoordinates
  obtain ⟨e⟩ := t.fundamentalGroup y
  refine ⟨e.symm.toMonoidHom.comp t.vertical, t.displacement.comp e.toMonoidHom,
    e.symm.injective.comp t.vertical_injective, t.displacement_surjective.comp e.surjective, ?_⟩
  ext g
  change e g ∈ t.displacement.ker ↔ ∃ v, e.symm (t.vertical v) = g
  rw [t.ker_displacement]
  exact exists_congr fun _ ↦ e.symm_apply_eq.symm

theorem HasEllipticBundle.fundamentalGroup (h : HasEllipticBundle E Y) (y : Y) :
    Group.IsSolvable (FundamentalGroup Y y) ∧ Group.IsVirtuallyNilpotent (FundamentalGroup Y y) ∧
      ¬Group.IsVirtuallyCyclic (FundamentalGroup Y y) := by
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  obtain ⟨e⟩ := t.fundamentalGroup y
  have := t.solvable
  have hr : e.symm.toMonoidHom.range.FiniteIndex := by
    rw [MonoidHom.range_eq_top.mpr e.symm.surjective]
    infer_instance
  refine ⟨Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective,
    virtuallyNilpotent_of_finiteIndex _ hr t.virtuallyNilpotent, fun _ ↦ ?_⟩
  exact t.not_virtuallyCyclic (Group.IsVirtuallyCyclic.of_surjective e.toMonoidHom e.surjective)

end ComplexGeometry
