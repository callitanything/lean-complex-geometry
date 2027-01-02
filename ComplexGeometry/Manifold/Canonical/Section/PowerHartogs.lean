module

import ComplexGeometry.Manifold.Canonical.Coordinates.Transition
public import ComplexGeometry.Manifold.Extension.Hartogs
public import ComplexGeometry.Manifold.Canonical.Section.Power
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Hartogs extension for canonical powers

The extension is performed on fixed chart domains. The transition identity extends
by continuity on each overlap, so choosing the preferred representative at each
point yields a global section. No compactness assumption is needed.
-/

public section

open Set
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {S : Set M} {m : ℤ}

/-- Sections are determined by their preferred coefficients on a dense set.
The coefficients themselves need only be continuous in each fixed frame. -/
theorem canonicalPower_ext_of_dense (hS : Dense S)
    {f g : canonicalPower E M m} (hfg : EqOn f.val g.val S) : f = g := by
  apply Subtype.ext
  funext p
  have he : EqOn (powerCoeff E m f.val p) (powerCoeff E m g.val p)
      ((chartAt E p).source ∩ S) := by
    intro x hx
    rw [powerCoeff, powerCoeff, hfg hx.2]
  have h := he.of_subset_closure (f.property p).continuousOn (g.property p).continuousOn
    inter_subset_left (hS.open_subset_closure_inter (chartAt E p).open_source)
  simpa only [powerCoeff_self] using h (mem_chart_source E p)

/-- Unique global extension for any integer power of the canonical line bundle
off a closed subset locally contained in a codimension-two coordinate plane. -/
theorem HasCodimTwoCharts.existsUnique_power_extension [FiniteDimensional ℂ E]
    (h : HasCodimTwoCharts E S) (hS : IsClosed S) {f : M → ℂ}
    (hf : ∀ p, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (powerCoeff E m f p) ((chartAt E p).source \ S)) :
    ∃! g : canonicalPower E M m, EqOn g.val f Sᶜ := by
  choose G hG hGf _ using fun p ↦ h.exists_extension hS (chartAt E p).open_source (hf p)
  have hchange (p q : M) : EqOn (G q) (fun x ↦ transition E p q x ^ m * G p x)
      ((chartAt E p).source ∩ (chartAt E q).source) := by
    let T := (chartAt E p).source ∩ (chartAt E q).source
    have hT : IsOpen T := (chartAt E p).open_source.inter (chartAt E q).open_source
    have he : EqOn (G q) (fun x ↦ transition E p q x ^ m * G p x) (T ∩ Sᶜ) := by
      intro x hx
      dsimp only
      rw [hGf q ⟨hx.1.2, hx.2⟩, hGf p ⟨hx.1.1, hx.2⟩]
      exact powerCoeff_change m f hx.1.1 hx.1.2
    exact he.of_subset_closure ((hG q).continuousOn.mono inter_subset_right)
      ((contMDiffOn_transition_zpow p q m).continuousOn.mul
        ((hG p).continuousOn.mono inter_subset_left))
      inter_subset_left (h.dense_compl.open_subset_closure_inter hT)
  let g : M → ℂ := fun x ↦ G x x
  have hg : g ∈ canonicalPower E M m := by
    intro p
    apply (hG p).congr
    intro x hx
    exact (hchange x p ⟨mem_chart_source E x, hx⟩).symm
  have heq : EqOn g f Sᶜ := by
    intro x hx
    exact (hGf x ⟨mem_chart_source E x, hx⟩).trans (powerCoeff_self m f x)
  exact ⟨⟨g, hg⟩, heq, fun _ hh ↦ canonicalPower_ext_of_dense h.dense_compl (hh.trans heq.symm)⟩

end ComplexGeometry
