module

public import ComplexGeometry.Sheaf.Module.RationalExtension.LiftCochain
public import ComplexGeometry.Topology.Cohomology.Cech.CupTransition

/-!
# Transport of both lifted edges to a common frame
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

private theorem transported_add {x a b d u v w : ℚ} {r s : ℂ}
    (hc : a + b + x * v = d) (hy : u + v = w) (he : r + x = s) :
    ((a : ℂ) + r * u, (u : ℂ)) + ((b : ℂ) + s * v, (v : ℂ)) =
    ((d : ℂ) + r * w, (w : ℂ)) := by
  subst d w s
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Rat.cast_add, Rat.cast_mul]
  ring

variable {y c : A (GX (TopCat.of X) ℚ) T.domain 1}

variable (E)

theorem edge_liftCochain_add
    (hy : d (GX (TopCat.of X) ℚ) T.domain 1 y = 0)
    (hc : IsTwistedLift (X := TopCat.of X) T.cocycle y c) (i j k : ι)
    (hi : W ≤ T.domain i) (hj : W ≤ T.domain j) (hk : W ≤ T.domain k) :
    edge (additiveSheaf (T.moduleSheaf E)).obj T.domain (T.liftCochain E y c) i j hi hj +
      edge (additiveSheaf (T.moduleSheaf E)).obj T.domain (T.liftCochain E y c) j k hj hk =
      edge (additiveSheaf (T.moduleSheaf E)).obj T.domain (T.liftCochain E y c) i k hi hk := by
  let v := T.liftCochain E y c
  let P := (additiveSheaf (T.moduleSheaf E)).obj
  apply Subtype.ext
  funext p
  change (show T.sections E W from edge P T.domain v i j hi hj).val p +
    (show T.sections E W from edge P T.domain v j k hj hk).val p =
    (show T.sections E W from edge P T.domain v i k hi hk).val p
  rw [T.edge_liftCochain E y c i j hi hj p, T.edge_liftCochain E y c j k hj hk p,
    T.edge_liftCochain E y c i k hi hk p]
  exact transported_add (hc i j k p (hi p.property) (hj p.property) (hk p.property))
    (Transition.value_add (X := TopCat.of X) y hy i j k p
      (hi p.property) (hj p.property) (hk p.property))
    (T.entry_add (T.mem_domain p) (hi p.property) (hj p.property))

end ComplexGeometry.RationalExtension
