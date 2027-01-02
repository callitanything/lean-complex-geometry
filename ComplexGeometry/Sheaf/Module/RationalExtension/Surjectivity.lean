module

import ComplexGeometry.Sheaf.Module.RationalExtension.LiftImage
public import ComplexGeometry.Sheaf.Module.RationalExtension.Arrows
public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
public import ComplexGeometry.Topology.Cohomology.Cech.CupTransition

/-!
# Surjectivity in degree one from two lifted classes
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

open CategoryTheory Opposite ANNS.ChapterII
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Singular

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

variable {y : A (GX (TopCat.of X) ℚ) T.domain 1}

theorem surjective_projection_one
    (hy : d (GX (TopCat.of X) ℚ) T.domain 1 y = 0)
    (hc : ∃ c, IsTwistedLift (X := TopCat.of X) T.cocycle y c)
    (hs : Submodule.span ℂ (range ![rationalCechClass E T.cover T.cocycle T.closed,
      rationalCechClass E T.cover y hy]) = ⊤) :
    Surjective (moduleCohomologyMap 1 (T.projection E)) := by
  obtain ⟨b,hb⟩ := exists_twistedLift_self (X := TopCat.of X) T.closed
  obtain ⟨c,hc⟩ := hc
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hs, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact T.rationalCechClass_mem_range E T.closed hb
  · exact T.rationalCechClass_mem_range E hy hc

end ComplexGeometry.RationalExtension
