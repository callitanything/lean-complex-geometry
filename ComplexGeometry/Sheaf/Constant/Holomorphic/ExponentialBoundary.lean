module

public import ANNS.ChapterII.ContinuousChernClass

/-!
# The continuous exponential boundary with a specified integral cocycle
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.LineClass

namespace ComplexGeometry

variable {X : TopCat.{0}} [T2Space X] [ParacompactSpace X] {I : Type} {U : I → Opens X}

open ExponentialSequence

theorem continuousChern_eq_kappa (hu : iSup U = ⊤) (g : A (units X) U 1)
    (hg : d (units X) U 1 g = 0) (b : A (scalars X) U 1)
    (he : cm U (exponential X) 1 b = g)
    (z : A (GX X ℤ) U 2) (hz : d (GX X ℤ) U 2 z = 0)
    (hb : d (scalars X) U 1 b = cm U (incl X) 2 z) :
    firstChern hu g hg = kappa (GX X ℤ) 2 hu (cl z hz) := by
  change deltaExp X 0 (globalMap (units X) 1 (leg (units X).obj 1 hu (cl g hg))) = _
  rw [global_apply]
  exact (boundary_lift (sequence_exact X) hu g hg b he z hz hb.symm).symm

end ComplexGeometry
