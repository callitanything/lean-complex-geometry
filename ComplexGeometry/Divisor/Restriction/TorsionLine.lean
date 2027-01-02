module

import ComplexGeometry.LineBundle.Exponential.LocalTorsion
import ComplexGeometry.Divisor.Restriction.PeriodBound
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import ComplexGeometry.Topology.Betti.Basic

/-!
# Torsion lines trivial near the whole divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E ι : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {F : LineCocycle E X ι} (s : F.sections)
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]
  [T2Space X] [CompactSpace X]

/-- With enough real periods, there are topologically trivial torsion
lines of every positive order which split near the support. -/
theorem exists_torsion_trivialOn_divisor (hs : s ≠ 0) (hc : IsPreconnected {x | s.val x = 0})
    (hb : ((2 * finrank ℂ (moduleCohomology (divisorStructureModule s) 1) : ℕ) : ℕ∞) <
      firstBettiNumber X)
    {n : ℕ} (hn : 0 < n) :
    ∃ (U : Opens X) (L : LineCocycle E X X), {x | s.val x = 0} ⊆ (U : Set X) ∧
      L.firstChern = 0 ∧ orderOf L.picardClass = n ∧ (L.restrict U).IsTrivial := by
  obtain ⟨_,U,hu,hU,he⟩ := exists_integralPeriod_zeroOn s hs hc hb
  obtain ⟨L,hL,ho,ht⟩ := exists_torsion_trivialOn_of_integralPeriod hu he hn
  exact ⟨U,L,hU,hL,ho,ht⟩

end ComplexGeometry.LineCocycle
