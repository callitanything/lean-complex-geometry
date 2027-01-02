module

public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Manifold.Quotient.QuotientModels
import ComplexGeometry.Torus.TranslationProjection

/-!
# Changing the model space of a torus covering
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace Y] [ChartedSpace E Y]

local instance torusSourceProper : ProperSpace E := FiniteDimensional.proper ℂ E
local instance torusTargetProper : ProperSpace F := FiniteDimensional.proper ℂ F

theorem HasTorusCover.of_translation_cover (j : E ≃L[ℂ] F)
    (L : Submodule ℤ F) [DiscreteTopology L] [IsZLattice ℝ L]
    {π : AddAction.orbitRel.Quotient L F → Y}
    (hπ : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ π)
    (hs : Surjective π) : HasTorusCover E Y := by
  have := FiniteDimensional.trans ℝ ℂ E
  have := FiniteDimensional.trans ℝ ℂ F
  let r := (j.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  let P := ZLattice.comap ℝ L r.toLinearMap
  have hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ (translationProjection L ∘ j) :=
    fun x ↦ (j.toDiffeomorph.isLocalDiffeomorph x).comp _ _
      (isLocalDiffeomorph_translationProjection L _)
  have ht : Surjective (translationProjection L ∘ j) :=
    (show Surjective (translationProjection L) from Quotient.mk_surjective).comp j.surjective
  have he (x y : E) : translationProjection P x = translationProjection P y ↔
      (translationProjection L ∘ j) x = (translationProjection L ∘ j) y := by
    simp only [comp_apply, translationProjection_eq_iff]
    change j (x - y) ∈ L ↔ _
    rw [map_sub]
  obtain ⟨e, _⟩ := exists_diffeomorph_of_same_fibers_models
    (isLocalDiffeomorph_translationProjection P) Quotient.mk_surjective hp ht he
  exact ⟨P, inferInstance, inferInstance, π ∘ e,
    fun x ↦ (e.isLocalDiffeomorph x).comp _ _ (hπ _), hs.comp e.surjective⟩

end ComplexGeometry
