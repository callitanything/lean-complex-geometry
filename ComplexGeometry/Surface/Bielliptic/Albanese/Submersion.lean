module

public import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient
public import ComplexGeometry.Surface.EllipticBundle.Period.BundlePeriods
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The differential of the horizontal projection is everywhere onto
-/

public section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

namespace BiellipticData.IsPresentation

variable {n m : ℕ} {d : BiellipticData n m} {E Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
  {π : d.Product → Y} (h : d.IsPresentation E π)

include h

theorem surjective_mfderiv_horizontal [DiscreteTopology (horizontalPeriods (π ∘ d.project))]
    {p : Y → EllipticQuotient (horizontalPeriods (π ∘ d.project))}
    (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
    (he : ∀ x, p (π (d.project x)) =
      translationProjection (horizontalPeriods (π ∘ d.project)) x.1) (y : Y) :
    Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y) := by
  let P : ℂ × ℂ → Y := π ∘ d.project
  have hP : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ P :=
    fun x ↦ (isLocalDiffeomorph_translationProjection d.lattice x).comp _ _
      (h.localDiffeomorph (d.project x))
  obtain ⟨x, hx⟩ := (h.surjective.comp (show Surjective d.project from Quotient.mk_surjective)) y
  let s : ℂ → Y := fun z ↦ P (z, x.2)
  have hs : ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ∞ s :=
    hP.contMDiff.comp ((contDiff_id.prodMk contDiff_const).contMDiff)
  have heq : p ∘ s = translationProjection (horizontalPeriods (π ∘ d.project)) := by
    funext z
    exact he (z, x.2)
  have hd := mfderiv_comp x.1 ((hp (s x.1)).mdifferentiableAt (by simp))
    ((hs x.1).mdifferentiableAt (by simp))
  rw [heq] at hd
  have hsur : Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ)
      (translationProjection (horizontalPeriods (π ∘ d.project))) x.1) :=
    ((isLocalDiffeomorph_translationProjection (horizontalPeriods (π ∘ d.project)) x.1).mfderivToContinuousLinearEquiv (by simp)).surjective
  rw [hd] at hsur
  have hsure : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p (s x.1)) := by
    intro v
    obtain ⟨w, hw⟩ := hsur v
    exact ⟨mfderiv 𝓘(ℂ) 𝓘(ℂ, E) s x.1 w, hw⟩
  have hsx : s x.1 = y := by simpa [s, P] using hx
  rw [hsx] at hsure
  exact hsure

end BiellipticData.IsPresentation

end ComplexGeometry
