module

import ComplexGeometry.Divisor.Factorization.CompactFactorCover
import ComplexGeometry.Fibration.Curve.PulledParameter
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Divisor.Factorization.FactorCover
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Presentations of vertical sections around one fiber

Compactness is only used on this fiber. The section need not have
any prescribed behavior away from the neighborhood under study.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle E M ι} {s : L.sections}
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) {b : B}

theorem exists_fiberFactorCover
    (ho : IsOpenMap p) (hc : IsClosedMap p) (hk : IsCompact (p ⁻¹' {b})) (hne : b ∈ range p)
    (hs : ∀ x, p x = b → ∀ᶠ y in 𝓝 x, s.val y = 0 → p y = b) :
    ∃ U : Opens B, b ∈ U ∧ (U : Set B) ⊆ (chartAt ℂ b).source ∧
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I),
        Nonempty (FactorCover (curveParameter b ∘ p) s (fiberTube hp.continuous U) I) := by
  have hfiber : (p ⁻¹' {b}).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, by simpa using hx⟩
  have ht : ∀ x ∈ p ⁻¹' {b},
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (curveParameter b ∘ p) x := by
    intro x hx
    have hpx : p x = b := by simpa using hx
    apply (contMDiffAt_curveParameter b).comp_of_eq (hp x)
    exact hpx
  have hz : ∀ x ∈ p ⁻¹' {b}, (curveParameter b ∘ p) x = 0 := by
    intro x hx
    have hpx : p x = b := by simpa using hx
    simp [hpx]
  have hn : ∀ x ∈ p ⁻¹' {b}, ¬ (curveParameter b ∘ p) =ᶠ[𝓝 x] 0 := by
    intro x hx
    exact curveParameter_comp_ne_zero hp.continuous ho (by simpa using hx)
  have hsupport : ∀ x ∈ p ⁻¹' {b}, ∀ᶠ y in 𝓝 x,
      s.val y = 0 → (curveParameter b ∘ p) y = 0 := by
    intro x hx
    have hpx : p x = b := by simpa using hx
    filter_upwards [hs x hpx] with y hy hsy
    simp [hy hsy]
  obtain ⟨V, hKV, hcover⟩ := exists_factorCover_near_compact hk hfiber ht hz hn hsupport
  let C : Opens B := ⟨(chartAt ℂ b).source, (chartAt ℂ b).open_source⟩
  obtain ⟨U, hbU, hUC, hUV⟩ := exists_fiberTube_le hp.continuous hc hKV
    (U := C) (mem_chart_source ℂ b)
  have hKU : p ⁻¹' {b} ⊆ (fiberTube hp.continuous U : Set M) := by
    intro x hx
    change p x ∈ U
    have hpx : p x = b := by simpa using hx
    simpa [hpx] using hbU
  obtain ⟨I, hI, hNI, hFC⟩ := hcover (fiberTube hp.continuous U) hKU hUV
  exact ⟨U, hbU, hUC, I, hI, hNI, hFC⟩

end ComplexGeometry.LineCocycle
