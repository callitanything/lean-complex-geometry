module

import ComplexGeometry.AnalyticSet.Arc.DetectingDisc
import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import ComplexGeometry.LineBundle.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A filling disc through a zero of a holomorphic section
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
  {ι : Type*} {L : LineCocycle E M ι} {s : L.sections}

/-- An isolated zero on a test disc is sufficient. Transversality
and a smoothness assumption on the zero set are unnecessary. -/
theorem LineCocycle.exists_filling_disk_of_section {x : M} {V : Opens M} (hs : s ≠ 0)
    (hv : ∀ y, s.val y ≠ 0 → y ∈ V) :
    ∃ d : ℂ → M, d 0 = x ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ d (ball 0 1) ∧
      ∃ j : C(UpperDisc.disc, V), ∀ z, (j z).val = d z.val := by
  let i := L.indexAt x
  have hi : ∀ᶠ y in 𝓝 x, y ∈ L.domain i :=
    (L.domain i).isOpen.mem_nhds (L.mem_domain x)
  have hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.coeff s.val i) x :=
    (s.property i x (L.mem_domain x)).contMDiffAt hi
  have hn : ¬ (L.coeff s.val i) =ᶠ[𝓝 x] 0 := by
    intro he
    have hz : ∀ᶠ y in 𝓝 x, s.val y = 0 := by
      filter_upwards [he, hi] with y hy hiy
      exact (L.coeff_eq_zero_iff s.val hiy).mp hy
    have hfreq := mem_closure_iff_frequently.mp ((L.dense_nonzero hs) x)
    obtain ⟨y, hy, hyz⟩ := (hfreq.and_eventually hz).exists
    exact hy hyz
  apply exists_filling_disk_of_equation hf hn
  filter_upwards [hi] with y hy hne
  exact hv y (fun hz ↦ hne ((L.coeff_eq_zero_iff s.val hy).mpr hz))

end ComplexGeometry
