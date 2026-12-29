module

public import ComplexGeometry.Sheaf.HolomorphicDeRham.Cotangent
public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero

/-!
# Global holomorphic one-forms and degree-zero cotangent cohomology
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open CategoryTheory Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U V : Opens X} {x : X}

variable (E X)

/-- The global space uses the same preferred covectors, without a
closedness condition on the forms. -/
def sectionsTopEquiv : holomorphicOneForms E X ≃ₗ[ℂ] sections E (⊤ : Opens X) where
  toFun s := ⟨fun y ↦ s.val y.val,by
    intro x _
    apply (show RegularAt s.val x from s.property x).congr
    exact Eventually.of_forall fun y ↦
      (representative_apply (fun z : (⊤ : Opens X) ↦ s.val z.val)
        (show y ∈ (⊤ : Opens X) from trivial)).symm⟩
  invFun t := ⟨fun x ↦ t.val ⟨x,trivial⟩,by
    intro x
    apply (regular t (show x ∈ (⊤ : Opens X) from trivial)).congr
    exact Eventually.of_forall fun y ↦ representative_apply _ (show y ∈ (⊤ : Opens X) from trivial)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation at the full open set, with the cohomology scalar
action identified with pointwise multiplication by constants. -/
def cohomologyZero :
    moduleCohomology (cotangent E X) 0 ≃ₗ[ℂ] holomorphicOneForms E X :=
  LinearEquiv.trans
    (show moduleCohomology (cotangent E X) 0 ≃ₗ[ℂ] sections E (⊤ : Opens X) from
      { toAddEquiv := moduleCohomologyZero (cotangent E X)
        map_smul' := by
          intro c x
          have h := moduleCohomologyZero_smul (cotangent E X) c x
          apply Subtype.ext
          funext y
          exact congrFun (congrArg Subtype.val h) y })
    (sectionsTopEquiv E X).symm

end ComplexGeometry.HolomorphicDeRham
