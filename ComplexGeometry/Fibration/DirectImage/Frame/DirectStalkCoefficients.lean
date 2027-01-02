module

import ComplexGeometry.Manifold.Immersion.SurjectiveGerms
import ComplexGeometry.LineBundle.Pullback.PullbackUnitStalk
public import ComplexGeometry.Fibration.RegularFiber.FiberPullback
public import ComplexGeometry.LineBundle.Pullback.PullbackUnit
public import ComplexGeometry.LineBundle.Stalk.LineStalk
public import ComplexGeometry.Sheaf.Finite.DirectImage.FiniteStalk

/-!
# The stalk of a direct image in the pullback frames
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]

open holomorphicGerms

namespace LineCocycle

variable {κ : Type*} (K : LineCocycle E M κ) [T2Space B]
  (hc : IsClosedMap i) (hf : (i ⁻¹' {x}).Finite)

/-- Coordinates in all the frames obtained from the same frame at the image. -/
def directStalkCoeffEquiv :
    moduleStalk ((holomorphicPushforward hi).obj (K.pullback hi).moduleSheaf) x ≃ₗ[ℂ]
      (∀ b : ↥(i ⁻¹' {x}), holomorphicGerms F b.val) :=
  (directStalkEquiv hi _ hc hf).trans
    (LinearEquiv.piCongrRight fun b ↦ (K.pullback hi).stalkEquiv b.val)

theorem directStalkCoeffEquiv_pullbackUnit (u : moduleStalk K.moduleSheaf x) :
    K.directStalkCoeffEquiv hi hc hf (moduleStalkMap x (K.pullbackUnit hi) u) =
      fiberPullback hi x (K.stalkEquiv x u) := by
  funext a
  rcases a with ⟨z,hz⟩
  change i z = x at hz
  subst x
  exact stalkEquiv_pullbackUnit hi u

include hc hf in
theorem surjective_stalkMap_pullbackUnit_iff :
    Surjective (moduleStalkMap x (K.pullbackUnit hi)) ↔
      Surjective (fiberPullback hi x) := by
  let e := K.directStalkCoeffEquiv hi hc hf
  constructor
  · intro h u
    obtain ⟨v,hv⟩ := h (e.symm u)
    refine ⟨K.stalkEquiv x v, ?_⟩
    exact (K.directStalkCoeffEquiv_pullbackUnit hi hc hf v).symm.trans
      ((congrArg e hv).trans (e.apply_symm_apply u))
  · intro h u
    obtain ⟨v,hv⟩ := h (e u)
    refine ⟨(K.stalkEquiv x).symm v,e.injective ?_⟩
    exact (K.directStalkCoeffEquiv_pullbackUnit hi hc hf _).trans
      ((congrArg (fiberPullback hi x) ((K.stalkEquiv x).apply_symm_apply v)).trans hv)

include hc hf in
theorem surjective_stalkMap_pullbackUnit_iff_immersion :
    Surjective (moduleStalkMap x (K.pullbackUnit hi)) ↔ Subsingleton ↥(i ⁻¹' {x}) ∧
      ∀ b, i b = x → Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b) :=
  (K.surjective_stalkMap_pullbackUnit_iff hi hc hf).trans (surjective_fiberPullback_iff hi x)

end LineCocycle

end ComplexGeometry
