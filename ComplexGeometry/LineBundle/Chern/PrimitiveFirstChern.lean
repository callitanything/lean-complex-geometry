module

public import ComplexGeometry.LineBundle.Chern.IntegralExponentialLine
import ComplexGeometry.Sheaf.Constant.Holomorphic.ExponentialBoundary
public import ComplexGeometry.LineBundle.Chern.Basic
import ComplexGeometry.LineBundle.Chern.IntegralCoboundary

/-!
# The first Chern class of the line defined by a logarithmic primitive
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.LineClass

namespace ComplexGeometry.HolomorphicCech

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {U : M → Opens M}
  (hU : ∀ x, x ∈ U x)
  (f : A (holomorphicAdditiveSheaf E M) U 1)
  {z : A (GX (TopCat.of M) ℤ) U 2}
  (hf : d (holomorphicAdditiveSheaf E M) U 1 f =
    cm U (constantToHolomorphic E M (Int.castAddHom ℂ)) 2 z)
  [T2Space M] [ParacompactSpace M]

open ContinuousAtlas ExponentialSequence

/-- The continuous exponential boundary recovers the integral cocycle with
its given sign. The cover need not be acyclic. -/
theorem chern_lineOfPrimitive (hu : iSup U = ⊤)
    (hz : d (GX (TopCat.of M) ℤ) U 2 z = 0) :
    chern (X := TopCat.of M) (lineOfPrimitive hU f hf).continuousCocycle =
      kappa (GX (TopCat.of M) ℤ) 2 hu (cl z hz) := by
  let D := (lineOfPrimitive hU f hf).continuousCocycle
  apply continuousChern_eq_kappa hu (edges (X := TopCat.of M) D) _
    (cm U (holomorphicToContinuous E M) 1 f) (continuous_edges_lineOfPrimitive hU f hf)
    z hz (continuous_coboundary f hf)

theorem firstChern_lineOfPrimitive (hu : iSup U = ⊤)
    (hz : d (GX (TopCat.of M) ℤ) U 2 z = 0) :
    (lineOfPrimitive hU f hf).firstChern =
      SingularEdge.sheafMap (TopCat.of M) ℤ 2 (kappa (GX (TopCat.of M) ℤ) 2 hu (cl z hz)) := by
  rw [LineCocycle.firstChern_eq_singularChern,singularChern,chern_lineOfPrimitive hU f hf hu hz]

end ComplexGeometry.HolomorphicCech
