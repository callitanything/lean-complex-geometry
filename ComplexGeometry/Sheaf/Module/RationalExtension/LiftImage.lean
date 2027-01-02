module

import ComplexGeometry.Sheaf.Module.RationalExtension.LiftClosed
public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
public import ComplexGeometry.Sheaf.Module.RationalExtension.Arrows
public import ComplexGeometry.Topology.Cohomology.Cech.CupTransition

/-!
# The lifted pair maps to the prescribed holomorphic class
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

variable {y c : A (GX (TopCat.of X) ℚ) T.domain 1}

variable (E)

/-- The Čech lift maps to the scalar class under the projection of sheaves.
Only the functorial map from Čech to sheaf cohomology is needed. -/
theorem rationalCechClass_mem_range
    (hy : d (GX (TopCat.of X) ℚ) T.domain 1 y = 0)
    (hc : IsTwistedLift (X := TopCat.of X) T.cocycle y c) :
    rationalCechClass E T.cover y hy ∈ LinearMap.range (moduleCohomologyMap 1 (T.projection E)) := by
  let F := additiveSheaf (T.moduleSheaf E)
  let a := T.liftCochain E y c
  have ha : d F T.domain 1 a = 0 := T.liftCochain_closed E hy hc
  refine ⟨kappa F 1 T.cover (cl a ha),?_⟩
  change Sheaf.H.map (additiveSheafMap (T.projection E)) 1
      (kappa F 1 T.cover (cl a ha)) =
    Sheaf.H.map (constantToHolomorphic E X (Rat.castHom ℂ).toAddMonoidHom) 1
      (kappa (GX (TopCat.of X) ℚ) 1 T.cover (cl y hy))
  rw [← kappa_natural, ← kappa_natural, cl_cm, cl_cm]
  rfl

end ComplexGeometry.RationalExtension
