module

import ComplexGeometry.LineBundle.Morphism.GlobalSectionMap
import ComplexGeometry.Divisor.LineBundle.LocalPower
import ComplexGeometry.Sheaf.Stalk.StalkSectionGlue
public import ComplexGeometry.Divisor.Structure.DivisorStalk
public import ComplexGeometry.Manifold.Germ.ScalarGerm
public import ComplexGeometry.Sheaf.Support.FiniteSupport
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Sheaf.LocallyFree

/-!
# From a compatible family of ambient germs to sections on a thickened divisor
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

open LineCocycle TopologicalSpace holomorphicGerms
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {ι : Type*}
  {L : LineCocycle E X ι} {s : L.sections}

/-- A family of ambient holomorphic germs which agrees locally along
the support defines a section on the divisor, with all multiplicities retained. -/
theorem restrict_ambient_germs (F : ∀ y : X, holomorphicGerms E y)
    (hF : ∀ x, s.val x = 0 → ∃ (U : Opens X) (_ : x ∈ U) (u : HolomorphicFunction E U),
      ∀ y (hy : y ∈ U), s.val y = 0 → ofOpen E hy u = F y) :
    ∃ w : moduleCohomology (divisorStructureModule s) 0, ∀ y,
      cohomologyZeroGerm _ y w = divisorGerm s (trivial E X) y (F y) := by
  let J := trivial E X
  let v := fun y ↦ divisorGerm s J y (F y)
  apply exists_cohomologyZeroGerm_of_forall_isStalkSectionAt (z := v)
  have hzero (y : X) (hy : s.val y ≠ 0) (a : holomorphicGerms E y) :
      divisorGerm s J y a = 0 := by
    rw [divisorGerm_eq_zero_iff]
    exact ((holomorphicGerms.isUnit_iff _).mpr ((value_sectionGerm s _).trans_ne hy)).dvd
  intro x
  by_cases hx : s.val x = 0
  · obtain ⟨U, hxU, u, hu⟩ := hF x hx
    let a := (J.localCoeffEquiv (U := U) (i := ()) le_top).symm u
    refine ⟨U,hxU,(divisorProjection s J).val.app (Opposite.op U) a, ?_⟩
    intro y hy
    change moduleGerm (divisorModule s J) hy _ = divisorGerm s J y (F y)
    rw [← divisorGerm_stalkEquiv_moduleGerm s hy a]
    by_cases hy0 : s.val y = 0
    · rw [← hu y hy hy0, stalkEquiv_trivial]
      simp [a,J]
    rw [hzero y hy0, hzero y hy0]
  · have ho : IsOpen {y | s.val y ≠ 0} := by
      exact isOpen_nonzero s
    refine ⟨⟨_,ho⟩, hx, 0, ?_⟩
    intro y hy
    exact (map_zero _).trans (hzero y hy _).symm

end ComplexGeometry.SurfaceIndex
