module

import ComplexGeometry.Torus.Hom
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import ComplexGeometry.Torus.TranslationProjection
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Translations and affine maps on translation quotients
-/

public section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (L : Submodule ℤ E) [DiscreteTopology L]
  (K : Submodule ℤ F) [DiscreteTopology K]

theorem isLocalDiffeomorph_torus_add (t : AddAction.orbitRel.Quotient L E) :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x ↦ x + t) := by
  obtain ⟨b, rfl⟩ := (show Surjective (translationProjection L) from Quotient.mk_surjective) t
  let d : E ≃ₘ[ℂ] E :=
    { toEquiv := Equiv.addRight b
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := by
        convert (contDiff_id.sub contDiff_const : ContDiff ℂ ∞ (fun x : E ↦ x - b)).contMDiff using 1
        funext x
        simp [sub_eq_add_neg] }
  apply isLocalDiffeomorph_of_surjective_chart (isLocalDiffeomorph_translationProjection L)
    (show Surjective (translationProjection L) from Quotient.mk_surjective)
  have he : (fun x ↦ x + translationProjection L b) ∘ translationProjection L =
      translationProjection L ∘ d := by
    funext x
    exact (Submodule.orbitRelQuotient_mk_add L x b).symm
  rw [he]
  exact fun x ↦ (d.isLocalDiffeomorph x).comp _ _ (isLocalDiffeomorph_translationProjection L _)

theorem exists_torus_affine (A : E →L[ℂ] F) (h : ∀ v ∈ L, A v ∈ K) (b : F) :
    ∃ q : AddAction.orbitRel.Quotient L E →+ AddAction.orbitRel.Quotient K F,
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ q ∧
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ (fun x ↦ q x + translationProjection K b) ∧
      (∀ x, q (translationProjection L x) = translationProjection K (A x)) ∧
      ∀ x, q (translationProjection L x) + translationProjection K b = translationProjection K (A x + b) := by
  obtain ⟨q, ⟨hq, he⟩, _⟩ := existsUnique_torusHom_of_linear L K A h
  refine ⟨q, hq, ?_, he, ?_⟩
  · exact (isLocalDiffeomorph_torus_add K (translationProjection K b)).contMDiff.comp hq
  · intro x
    rw [he]
    exact (Submodule.orbitRelQuotient_mk_add K (A x) b).symm

end ComplexGeometry
