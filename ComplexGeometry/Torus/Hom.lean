module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import ComplexGeometry.Torus.TranslationProjection
public import ComplexGeometry.Manifold.Quotient.QuotientModels

/-!
# Descending a complex linear map of lattices to a holomorphic homomorphism
-/

public section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (L : Submodule ℤ E) [DiscreteTopology L]
  (K : Submodule ℤ F) [DiscreteTopology K]

theorem existsUnique_torusHom_of_linear (A : E →L[ℂ] F) (h : ∀ v ∈ L, A v ∈ K) :
    ∃! q : AddAction.orbitRel.Quotient L E →+ AddAction.orbitRel.Quotient K F,
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ q ∧
      ∀ x, q (translationProjection L x) = translationProjection K (A x) := by
  let q : AddAction.orbitRel.Quotient L E → AddAction.orbitRel.Quotient K F :=
    Quotient.lift (translationProjection K ∘ A) (by
      intro x y hxy
      apply (translationProjection_eq_iff K).mpr
      rw [← map_sub]
      exact h (x - y) ((translationProjection_eq_iff L).mp (Quotient.sound hxy)))
  have hq (x : E) : q (translationProjection L x) = translationProjection K (A x) := rfl
  have hadd (a b : AddAction.orbitRel.Quotient L E) : q (a + b) = q a + q b := by
    obtain ⟨x, rfl⟩ := (show Surjective (translationProjection L) from Quotient.mk_surjective) a
    obtain ⟨y, rfl⟩ := (show Surjective (translationProjection L) from Quotient.mk_surjective) b
    rw [← Submodule.orbitRelQuotient_mk_add, hq, hq, hq, map_add]
    exact Submodule.orbitRelQuotient_mk_add K (A x) (A y)
  let Q : AddAction.orbitRel.Quotient L E →+ AddAction.orbitRel.Quotient K F :=
    AddMonoidHom.mk' q hadd
  refine ⟨Q, ⟨?_, hq⟩, ?_⟩
  · apply contMDiff_of_surjective_chart (isLocalDiffeomorph_translationProjection L)
      (show Surjective (translationProjection L) from Quotient.mk_surjective)
    have he : Q ∘ translationProjection L = translationProjection K ∘ A := funext hq
    rw [he]
    exact (isLocalDiffeomorph_translationProjection K).contMDiff.comp A.contDiff.contMDiff
  · intro q' hq'
    ext y
    obtain ⟨x, rfl⟩ := (show Surjective (translationProjection L) from Quotient.mk_surjective) y
    exact (hq'.2 x).trans (hq x).symm

end ComplexGeometry
