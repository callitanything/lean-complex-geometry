module

import ComplexGeometry.Divisor.Restriction.TorsionLine
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorFrameAlong
import ComplexGeometry.Surface.Divisor.Cohomology.AdjointRestriction
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.LineBundle.Section.Identity

/-!
# A cohomological bound from a torsion line trivial near a divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory Module

variable {E X : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {F : LineCocycle E X ι} (s : F.sections)
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]
  [T2Space X] [CompactSpace X]

/-- The estimate retains the full equation of the divisor. -/
theorem exists_torsion_divisor_inequality (hs : s ≠ 0) (hc : IsPreconnected {x | s.val x = 0})
    (hb : ((2 * finrank ℂ (moduleCohomology (divisorStructureModule s) 1) : ℕ) : ℕ∞) <
      firstBettiNumber X)
    {n : ℕ} (hn : 0 < n) :
    ∃ A : LineCocycle E X X, A.firstChern = 0 ∧ orderOf A.picardClass = n ∧
      Nonempty (divisorStructureModule s ≅ divisorModule s A) ∧
      finrank ℂ (moduleCohomology (divisorStructureModule s) 1) ≤
        finrank ℂ (A.cohomology 1) + finrank ℂ ((F.homLine A).cohomology 2) := by
  obtain ⟨U,A,hU,hA,ho,ht⟩ := exists_torsion_trivialOn_divisor s hs hc hb hn
  obtain ⟨e⟩ := trivial_divisorModule_of_isTrivial_restrict (s := s) (K := A) (U := U)
    (fun _ hx ↦ hU hx) ht
  refine ⟨A,hA,ho,⟨e⟩,?_⟩
  rw [(moduleCohomologyEquiv 1 e).finrank_eq]
  exact (IsCompactDivisor.of_dense (dense_nonzero hs)).finrank_one_le_ambient A

end ComplexGeometry.LineCocycle
