module

import ComplexGeometry.Sheaf.Module.RationalExtension.LiftEdges
public import ComplexGeometry.Sheaf.Module.RationalExtension.LiftCochain
public import ComplexGeometry.Topology.Cohomology.Cech.CupTransition

/-!
# Closedness of the lifted Čech pair on triple intersections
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

theorem liftCochain_closed
    (hy : d (GX (TopCat.of X) ℚ) T.domain 1 y = 0)
    (hc : IsTwistedLift (X := TopCat.of X) T.cocycle y c) :
    d (additiveSheaf (T.moduleSheaf E)) T.domain 1 (T.liftCochain E y c) = 0 := by
  funext t
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
    ⟨t 0,t 1,t 2,by funext l; fin_cases l <;> rfl⟩
  let W := meet (X := TopCat.of X) T.domain ![i,j,k]
  have hi : W ≤ T.domain i := fun _ h ↦ h 0
  have hj : W ≤ T.domain j := fun _ h ↦ h 1
  have hk : W ≤ T.domain k := fun _ h ↦ h 2
  let P := (additiveSheaf (T.moduleSheaf E)).obj
  refine (OrderedCech.delta_one P T.domain (T.liftCochain E y c) i j k hi hj hk).trans ?_
  rw [← T.edge_liftCochain_add E hy hc i j k hi hj hk]
  change _ = 0
  abel

end ComplexGeometry.RationalExtension
