module

public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Fibration.BaseChange.Parameter.RootRatioReduced
public import ComplexGeometry.Fibration.BaseChange.Parameter.RootRatioFiber

/-!
# Properties of the root coordinate along and off the central fiber
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)

theorem parameter_pow (r : D.Cover) :
    D.parameter r ^ D.multiplicity = f (D.projection r) := by
  exact (LineCocycle.Root.sectionRatio_pow D.sectionOf r).trans (D.equation r.base)

theorem parameter_eq_zero_iff (r : D.Cover) :
    D.parameter r = 0 ↔ f (D.projection r) = 0 := by
  constructor
  · intro h
    rw [← D.parameter_pow r, h, zero_pow D.positive.ne']
  · intro h
    by_contra hn
    exact (pow_ne_zero D.multiplicity hn) (by rw [D.parameter_pow r, h])

theorem existsUnique_over_ne_zero (x : M) (z : ℂ) (hz : z ≠ 0) (h : z ^ D.multiplicity = f x) :
    ∃! r : D.Cover, D.projection r = x ∧ D.parameter r = z := by
  apply LineCocycle.Root.existsUnique_sectionRatio D.sectionOf x z hz
  simpa only [D.equation x] using h

variable [IsManifold 𝓘(ℂ, E) ∞ M]

theorem contMDiff_parameter : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ D.parameter := by
  exact LineCocycle.Root.contMDiff_sectionRatio D.sectionOf

theorem reduced_parameter (hd : D.IsReduced) (r : D.Cover) :
    IsReducedEquationAt E (D.parameter ⁻¹' {0}) D.parameter r := by
  have he : D.parameter ⁻¹' {0} = D.projection ⁻¹' (f ⁻¹' {0}) := by
    ext q
    exact D.parameter_eq_zero_iff q
  rw [he]
  exact LineCocycle.Root.isReducedEquationAt_sectionRatio D.sectionOf hd r

end RootPresentation

end ComplexGeometry
