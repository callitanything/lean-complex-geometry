module

import ComplexGeometry.Algebra.AbelianGroup.TorsionExponent
public import ComplexGeometry.Surface.Inoue.Basic
public import ComplexGeometry.Surface.Inoue.TypeM.Homology
import ComplexGeometry.Surface.Inoue.TypeN.Homology
public import ComplexGeometry.Algebra.Lattice.Shear.ShearRelations
public import Mathlib.GroupTheory.Torsion

/-!
# The integral period group in the three Inoue constructions
-/

public section

namespace ComplexGeometry

theorem InoueNMatrix.torsion (d : InoueNMatrix) :
    Nonempty (AddCommGroup.torsion (FirstHomology d.Surface) ≃+ d.Coinvariants) :=
  d.firstHomology.elim torsion_equiv_after_int

theorem InoueMData.torsion (d : InoueMData) :
    Nonempty (AddCommGroup.torsion (FirstHomology d.Surface) ≃+ d.Coinvariants) :=
  d.firstHomology.elim torsion_equiv_after_int

theorem IsInoueSurface.firstHomology {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] (h : IsInoueSurface E Y) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A), Nonempty (FirstHomology Y ≃+ ℤ × A) := by
  obtain ⟨_, H, p, hg, hp, _⟩ := h
  cases hg with
  | translation d =>
    rw [← d.group_eq] at hp
    exact ⟨_, _, d.data.finite_coinvariants, d.data.firstHomology_of_quotient hp⟩
  | shear d =>
    rw [← d.group_eq] at hp
    exact ⟨_, _, d.finite_coinvariants, d.firstHomology_of_quotient hp⟩

end ComplexGeometry
