module

import ComplexGeometry.Analysis.Gluing.Charts.ChartParameter
import ComplexGeometry.Fibration.Section.Chart.FiberSolutions
public import ComplexGeometry.Fibration.Section.Chart.FiberTransitions
public import ComplexGeometry.Fibration.Section.Chart.FiniteFiberCover
public import ComplexGeometry.LineBundle.Pullback.Basic
public import ComplexGeometry.Manifold.Embedding.EmbeddedAtlas
import ComplexGeometry.Fibration.Section.Chart.PatchSection

/-!
# A holomorphic family of normalized coefficients for a line

Use the fiber atlas only to test the rank assumption. The resulting
coefficients use one cover of patches on the ambient space.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.FiberPatch

variable {E F M B κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B} {b c : B} {L : LineCocycle E M κ}

variable {ι : Type*} {Q : ι → FiberPatch F p b L}
  [FiniteDimensional ℂ F] {t : ℂ}

theorem CoversAt.exists_analytic_family [Finite ι] (h : CoversAt Q t)
    (hcl : IsClosedMap p)
    (hr : ∀ᶠ s in 𝓝 t, ∃ A : EmbeddedAtlas F E (p ⁻¹' {(chartAt ℂ b).symm s}),
      letI := A.chartedSpace
      Module.finrank ℂ (L.pullback A.contMDiff_val).sections = 1) :
    ∃ i, ∃ w ∈ interior (Q i).K, ∃ u : ℂ → ι → F → ℂ, ∀ᶠ s in 𝓝 t, CoversAt Q s ∧
      (equations Q).SectionAt s (u s) ∧ u s i w = 1 ∧
      ∀ j, ∀ y ∈ interior (Q j).K, AnalyticAt ℂ (fun z : F × ℂ ↦ u z.2 j z.1) (y, s) := by
  obtain ⟨A, hA⟩ := hr.self_of_nhds
  obtain ⟨f, hf, i, w, hw, hn⟩ := h.exists_sectionAt A hA
  have he := h.separates A hA (solves_of_sectionAt hf) hw hn
  have hc := h.eventually hcl
  have hsec : ∀ᶠ s in 𝓝 t, ∃ f, (equations Q).SectionAt s f ∧ ∃ i, ∃ x ∈ (Q i).K, f i x ≠ 0 := by
    filter_upwards [hr, hc] with s hs hs'
    obtain ⟨A', hA'⟩ := hs
    obtain ⟨g, hg, j, x, hx, hne⟩ := hs'.exists_sectionAt A' hA'
    exact ⟨g, hg, j, x, interior_subset hx, hne⟩
  have hsep : ∀ᶠ s in 𝓝 t, ∀ g, (equations Q).SectionAt s g → g i w = 1 →
      (equations Q).Separates s i w := by
    filter_upwards [hr, hc] with s hs hs' g hg hg'
    obtain ⟨A', hA'⟩ := hs
    exact hs'.separates A' hA' (solves_of_sectionAt hg) hw (hg'.trans_ne one_ne_zero)
  obtain ⟨u, hu⟩ := he.exists_analytic_family hw (hc.mono fun _ hs ↦ hs.covers) hsec hsep
  exact ⟨i, w, hw, u, hc.and hu⟩

end ComplexGeometry.LineCocycle.FiberPatch
