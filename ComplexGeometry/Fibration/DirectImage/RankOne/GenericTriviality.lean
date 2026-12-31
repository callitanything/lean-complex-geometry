module

public import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber
public import ComplexGeometry.Fibration.Section.FiberEvaluation
public import ComplexGeometry.Fibration.DirectImage.RankOne.GenericDirectLine

/-!
# Trivial restrictions and evaluation of a direct image

The dimension is deduced from connectedness and triviality on
the same fibers. The evaluation test also works at a single value.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory

variable {E F ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} (hpr : IsProperMap p)

include hpr

theorem generic_rank_one_of_trivial_restriction
    (ht : ∀ᶠ b in Filter.codiscrete B, ∃ hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      IsConnected (p ⁻¹' {b}) ∧ L.IsTrivialOnRegularFiber e hp b hd) :
    ∀ᶠ b in Filter.codiscrete B, ∃ hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFiberSectionDimension e hp L b hd = 1 := by
  filter_upwards [ht] with b hb
  obtain ⟨hd, hconn, htriv⟩ := hb
  exact ⟨hd, htriv.dimension_eq_one e hp (hpr.isCompact_preimage isCompact_singleton) hconn⟩

theorem evaluationHom_ne_zero_of_trivial_restriction {κ : Type*} {A : LineCocycle ℂ B κ}
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)
    (b : B) (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hc : IsPreconnected (p ⁻¹' {b})) (ht : L.IsTrivialOnRegularFiber e hp b hd) :
    ∀ x, p x = b → (evaluationHom hp φ.hom).val x ≠ 0 := by
  apply evaluationHom_ne_zero_of_torsion e hp φ b hd
    (hpr.isCompact_preimage isCompact_singleton) hc
  let C := regularFiberAtlas e hp b hd
  let := C.chartedSpace
  let := C.isManifold
  refine ⟨1, by norm_num, ?_⟩
  change ((L.pullback C.contMDiff_val).power (1 : ℤ)).IsTrivial
  rw [power_one]
  exact ht

theorem eventually_evaluationHom_ne_zero {κ : Type*} {A : LineCocycle ℂ B κ}
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)
    (ht : ∀ᶠ b in Filter.codiscrete B, ∃ hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      IsConnected (p ⁻¹' {b}) ∧ L.IsTrivialOnRegularFiber e hp b hd) :
    ∀ᶠ b in Filter.codiscrete B, ∀ x, p x = b → (evaluationHom hp φ.hom).val x ≠ 0 := by
  filter_upwards [ht] with b hb
  obtain ⟨hd, hconn, htriv⟩ := hb
  exact evaluationHom_ne_zero_of_trivial_restriction e hp hpr φ b hd hconn.isPreconnected htriv

end ComplexGeometry.LineCocycle
