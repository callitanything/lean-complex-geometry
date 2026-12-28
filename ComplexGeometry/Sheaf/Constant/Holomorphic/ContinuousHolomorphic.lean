module

public import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic
public import ANNS.ChapterII.ContinuousExponential

/-!
# Forgetting holomorphic regularity in the additive coefficient sheaf
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.LineClass

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

variable (E M)

/-- The map on additive functions used to compare integral coboundaries. -/
def holomorphicToContinuous :
    holomorphicAdditiveSheaf E M ⟶ ExponentialSequence.scalars (TopCat.of M) where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom {
      toFun := fun s ↦
        let f : HolomorphicFunction E (U.unop : Opens M) := s
        ⟨f,f.contMDiff.continuous⟩
      map_zero' := by apply Subtype.ext; rfl
      map_add' := by intro a b; apply Subtype.ext; rfl
    }
    naturality := by
      intro U V i
      ext s
      apply Subtype.ext
      rfl
  }

theorem constantToHolomorphic_comp_continuous :
    constantToHolomorphic E M (Int.castAddHom ℂ) ≫ holomorphicToContinuous E M =
      ExponentialSequence.incl (TopCat.of M) := by
  ext U s
  apply Subtype.ext
  rfl

end ComplexGeometry
