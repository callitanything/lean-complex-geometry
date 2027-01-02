module

import ComplexGeometry.Surface.Period.Trace.Periods
import ComplexGeometry.Sheaf.Duality.Dimensions
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.Sheaf.Comparison.ANNS.LineCohomology
import ComplexGeometry.Sheaf.Duality.Groups.Sections

/-!
# Rank two duality and the exclusion of first Betti number three
-/

@[expose] public noncomputable section

open ComplexGeometry.ANNSComparison ComplexGeometry.SerreDuality

open ComplexGeometry Module CategoryTheory TopologicalSpace ComplexGeometry.HolomorphicModule
open scoped ContDiff Manifold
namespace ComplexGeometry.SurfaceAnalysis

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

theorem no_three (h : finrank ℂ E = 2) (ha : algebraicDimension E M = 0)
    (hk : (canonicalLine E M).IsTrivial) (hq : finrank ℂ (holomorphicCohomology E M 1) = 2) :
    firstBettiNumber M ≠ 3 := by
  intro hb
  let e := model E h
  have hz := vanishes_structure E M e (q := 3) (by decide)
  obtain ⟨N,π,hf,hs,h₂⟩ := Potentials.exists_rank_two_of_three h ha hb hq hz
  have hr : HasFrames E M N 2 := by
    intro p
    obtain ⟨V,hp,s,hs⟩ := hf p
    exact ⟨V,hp,s,hs⟩
  have hu := dual_frames E M e N (r:=2) hr hk π hs
  have hc := dual_structure E M e
  rw [h₂,hc,hk.finrank_eq_one] at hu
  exact absurd hu (by decide)

theorem image_numbers (h : finrank ℂ E = 2)
    (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] :
    (finrank ℂ ((canonicalLine E M).cohomology 1) =
      finrank ℂ (holomorphicCohomology E M 1)) ∧
    (finrank ℂ ((canonicalLine E M).cohomology 2) = 1) ∧
    (∀ (ι : Type) (L : LineCocycle E M ι),
      finrank ℂ (L.cohomology 2) = finrank ℂ (L.homLine (canonicalLine E M)).sections) := by
  let e := model E h
  refine ⟨dual_canonical E M e (by decide),
    (dual_canonical E M e (l:=0) (by decide)).trans (structureZero E M), ?_⟩
  intro ι L
  exact (dual_line E M e L (l:=0) (by decide)).trans (L.homLine (canonicalLine E M)).cohomologyZero.finrank_eq

end ComplexGeometry.SurfaceAnalysis
