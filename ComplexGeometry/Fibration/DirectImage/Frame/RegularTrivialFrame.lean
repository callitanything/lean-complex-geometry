module

import ComplexGeometry.Fibration.DirectImage.RankOne.GenericDirectLine
import ComplexGeometry.Fibration.DirectImage.RankOne.GenericTriviality
public import ComplexGeometry.Fibration.DirectImage.Frame.DirectFrame
public import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber

/-!
# Local generators with no zeros over the regular values
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

open Module

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [T2Space X] [PreconnectedSpace X]
  {ι : Type*} {L : LineCocycle E X ι}
  (hpr : IsProperMap p)
  (ht : ∀ a : B, ∀ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
    IsConnected (p ⁻¹' {a}) ∧ L.IsTrivialOnRegularFiber e hp a hd)

include hpr ht in
theorem exists_directFrame_ne_zero_of_regular_trivial (b : B) :
    ∃ U : Opens B, b ∈ U ∧ ∃ s : L.sectionsOn (fiberTube hp.continuous U),
      IsDirectFrame hp s ∧ ∀ y : fiberTube hp.continuous U,
        (∀ x, p x = p y.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) → s.val y ≠ 0 := by
  obtain ⟨A, ⟨φ⟩⟩ := exists_directImageLine_of_regular_rank_one hp hpr
    (fun a hd ↦ (ht a hd).2.dimension_eq_one e hp
      (hpr.isCompact_preimage isCompact_singleton) (ht a hd).1)
  let U := A.domain (A.indexAt b)
  let t : A.sectionsOn U := A.localFrame le_rfl
  refine ⟨U, A.mem_domain b, directApp hp φ.hom U t,
    isDirectFrame_directApp hp φ (A.localFrame_ne_zero le_rfl), ?_⟩
  intro y hd
  rw [directApp_apply]
  apply mul_ne_zero
  · exact evaluationHom_ne_zero_of_trivial_restriction e hp hpr φ (p y.val) hd
      (ht (p y.val) hd).1.isPreconnected (ht (p y.val) hd).2 y.val rfl
  · exact A.localFrame_ne_zero le_rfl _

end LineCocycle

end ComplexGeometry
