module

import ComplexGeometry.Manifold.OneForm.Period.LocalLift
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.OneForm.Period.LatticePrimitives

/-!
# Pulling back the forms of a period curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LatticePrimitives

open Module

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : Submodule ℤ (J → ℂ)}
  (D : LatticePrimitives E X L)
  [Fintype J] [DiscreteTopology L]
  {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  (A : LatticePrimitives ℂ C L) {q : X → C} (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q)
  (he : A.periodMap ∘ q = D.periodMap)

include hq he in
theorem forms_comp_apply (j : J) (x : X) (w : E) :
    (D.forms j).val x w = (A.forms j).val (q x) (modelDifferential E ℂ q x w) := by
  have hπ : ∀ᶠ y in 𝓝 x,
      translationProjection L ((A.lift (q x) ∘ q) y) = D.periodMap y := by
    filter_upwards [((A.domain (q x)).isOpen.preimage hq.continuous).mem_nhds
      (show x ∈ q ⁻¹' A.domain (q x) from A.center _)] with y hy
    exact (A.periodMap_eq (x := q y) hy).symm.trans (congrFun he y)
  rw [D.differential_coord ((A.continuousAt_lift (A.center _)).comp (hq x).continuousAt) hπ j,
    A.differential _ j _ (A.center _)]
  exact DFunLike.congr_fun (mfderiv_comp x
    ((A.holomorphic _ j _ (A.center _)).mdifferentiableAt (by simp))
    ((hq x).mdifferentiableAt (by simp))) w

private def evaluate (x : X) (w : E) : holomorphicOneForms E X →ₗ[ℂ] ℂ where
  toFun α := α.val x w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hq he in
theorem linearIndependent_of_comp (hi : LinearIndependent ℂ D.forms) :
    LinearIndependent ℂ A.forms := by
  refine (Fintype.linearIndependent_iff (R := ℂ) (v := A.forms)).mpr ?_
  intro g hg j
  refine (Fintype.linearIndependent_iff (R := ℂ) (v := D.forms)).mp hi g ?_ j
  apply Subtype.ext
  funext x
  apply ContinuousLinearMap.ext
  intro w
  have hh := congrArg (evaluate (q x) (modelDifferential E ℂ q x w)) hg
  change evaluate x w (∑ j, g j • D.forms j) = evaluate x w 0
  simp only [map_sum,map_smul,map_zero] at hh ⊢
  exact (Finset.sum_congr rfl fun j _ ↦
    congrArg (g j • ·) (D.forms_comp_apply A hq he j x w)).trans hh

end ComplexGeometry.LatticePrimitives
