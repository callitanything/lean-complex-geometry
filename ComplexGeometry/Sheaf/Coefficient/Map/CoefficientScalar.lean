module

public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic

/-!
# Scaling the coefficient homomorphism in singular-to-holomorphic comparison
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open ANNS.AlgebraicTopology
open scoped ContDiff Manifold

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  {G : Type} [AddCommGroup G]

variable (E M)

theorem constantToHolomorphic_smul (c : ℂ) (φ : G →+ ℂ) :
    constantToHolomorphic E M (c • φ) =
      constantToHolomorphic E M φ ≫
        additiveSheafMap (scalarEnd (SheafOfModules.unit (holomorphicStructureSheaf E M)) c) := by
  ext U s
  cases U using Opposite.rec with
  | op U =>
    change (show HolomorphicFunction E U from
        (constantToHolomorphic E M (c • φ)).hom.app (op U) s) =
      (scalarEnd (SheafOfModules.unit (holomorphicStructureSheaf E M)) c).val.app (op U)
        ((constantToHolomorphic E M φ).hom.app (op U) s)
    rw [scalarEnd_app]
    ext x
    rfl

theorem singularToHolomorphic_smul [T2Space M] [ParacompactSpace M]
    (c : ℂ) (φ : G →+ ℂ) {n : ℕ} (x : SingularCohomology M G n) :
    singularToHolomorphic E M (c • φ) n x = c • singularToHolomorphic E M φ n x := by
  change Sheaf.H.map (constantToHolomorphic E M (c • φ)) n _ =
    Sheaf.H.map (additiveSheafMap
      (scalarEnd (SheafOfModules.unit (holomorphicStructureSheaf E M)) c)) n
      (Sheaf.H.map (constantToHolomorphic E M φ) n _)
  rw [constantToHolomorphic_smul, Sheaf.H.map_comp_apply]

end ComplexGeometry
