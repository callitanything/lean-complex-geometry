module

public import ComplexGeometry.Sheaf.Module.RationalExtension.Arrows
public import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic
public import ComplexGeometry.Sheaf.Module.RationalExtension.PairFormulas
public import ComplexGeometry.Analysis.Hypersurface.Path.CodimensionTwo
public import TauCeti.Analysis.Complex.Hartogs
public import ComplexGeometry.Analysis.PuncturedSpace.Punctured
public import ComplexGeometry.Manifold.Canonical.Descent.StandardVolume
public import ComplexGeometry.Manifold.Canonical.Section.PowerLocal
public import ComplexGeometry.Manifold.Canonical.Section.PowerOperations
public import ComplexGeometry.Manifold.Canonical.Section.Pullback
public import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
public import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import ComplexGeometry.Manifold.Quotient.DeckDescent
public import ComplexGeometry.Topology.Cohomology.Cech.CupTransition

/-!
# Čech pairs with values in the triangular sheaf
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

variable (E) (y c : A (GX (TopCat.of X) ℚ) T.domain 1)

/-- On the edge indexed by `i,j`, the pair has coordinates `(cᵢⱼ, yᵢⱼ)`
in frame `i`. -/
def liftCochain : A (additiveSheaf (T.moduleSheaf E)) T.domain 1 :=
  fun t ↦ T.inFrame (E := E) (V := meet (X := TopCat.of X) T.domain t)
    (i := t 0) (fun _ h ↦ h 0)
    (cm T.domain (constantToHolomorphic E X (Rat.castHom ℂ).toAddMonoidHom) 1 c t)
    (cm T.domain (constantToHolomorphic E X (Rat.castHom ℂ).toAddMonoidHom) 1 y t)

theorem projection_liftCochain :
    cm T.domain (additiveSheafMap (T.projection E)) 1 (T.liftCochain E y c) =
      cm T.domain (constantToHolomorphic E X (Rat.castHom ℂ).toAddMonoidHom) 1 y := rfl

/-- In the stored pair the first coordinate includes transport from `i`
to the preferred frame at the point of evaluation. -/
theorem edge_liftCochain (i j : ι) (hi : W ≤ T.domain i)
    (hj : W ≤ T.domain j) (p : W) :
    (show T.sections E W from edge (additiveSheaf (T.moduleSheaf E)).obj T.domain
      (T.liftCochain E y c) i j hi hj).val p =
      ((Transition.value (X := TopCat.of X) (G := ℚ) c i j p : ℂ) + T.entry (T.indexAt p) i p *
        (Transition.value (X := TopCat.of X) (G := ℚ) y i j p : ℂ), (Transition.value (X := TopCat.of X) (G := ℚ) y i j p : ℂ)) := by
  rw [Transition.value_edge (X := TopCat.of X) c i j hi hj p, Transition.value_edge (X := TopCat.of X) y i j hi hj p]
  rfl

end ComplexGeometry.RationalExtension
