module

import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdgeCriterion
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero
public import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdge

/-!
# Global degree-one classes as sections of a higher direct image
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
  {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)
  (A : SheafOfModules.{0} (holomorphicStructureSheaf E M))

/-- The degree-one Leray edge homomorphism, with complex coefficients. -/
def moduleFirstEdge :
    moduleCohomology A 1 →ₗ[ℂ] moduleCohomology (higherDirectImage hf A 1) 0 where
  toFun x := (moduleCohomologyZero _).symm
    (DirectImage.edge (holomorphicFunctionsMap hf).ringMap (injectiveResolution A) x)
  map_add' := by
    intro x y
    simp only [map_add]
  map_smul' := by
    intro c x
    apply (moduleCohomologyZero (higherDirectImage hf A 1)).injective
    rw [moduleCohomologyZero_smul]
    simp only [AddEquiv.apply_symm_apply]
    let s : Oka.Transfer.Coeff (holomorphicStructureSheaf F N) ⊤ :=
      (⟨fun _ ↦ c, contMDiff_const⟩ : HolomorphicFunction F (⊤ : Opens N))
    have h := DirectImage.edge_smul (holomorphicFunctionsMap hf).ringMap (injectiveResolution A) s x
    change DirectImage.edge (holomorphicFunctionsMap hf).ringMap (injectiveResolution A) (c • x) =
      (scalarEnd (higherDirectImage hf A 1) c).val.app (op ⊤)
        (DirectImage.edge (holomorphicFunctionsMap hf).ringMap (injectiveResolution A) x) at h
    exact h

theorem moduleFirstEdge_injective
    (h₁ : Subsingleton (moduleCohomology ((holomorphicPushforward hf).obj A) 1)) :
    Function.Injective (moduleFirstEdge hf A) := by
  intro x y h
  apply DirectImage.edge_injective (holomorphicFunctionsMap hf).ringMap (injectiveResolution A) h₁
  apply (moduleCohomologyZero (higherDirectImage hf A 1)).symm.injective
  exact h

theorem moduleFirstEdge_surjective
    (h₂ : Subsingleton (moduleCohomology ((holomorphicPushforward hf).obj A) 2)) :
    Function.Surjective (moduleFirstEdge hf A) := by
  intro y
  obtain ⟨x, hx⟩ := DirectImage.edge_surjective (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution A) h₂ (moduleCohomologyZero (higherDirectImage hf A 1) y)
  refine ⟨x, ?_⟩
  change (moduleCohomologyZero (higherDirectImage hf A 1)).symm
    (DirectImage.edge (holomorphicFunctionsMap hf).ringMap (injectiveResolution A) x) = y
  rw [hx, AddEquiv.symm_apply_apply]

end ComplexGeometry
