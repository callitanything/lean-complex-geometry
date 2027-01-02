module

import ComplexGeometry.Analysis.CriticalLocus.CountableCriticalValues
import ComplexGeometry.Curve.Chart.CurveCharts
import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import ComplexGeometry.Topology.Map.Compact.CountableImage

/-!
# Critical values of a holomorphic map to a curve

A statement on subsets in a single pair of charts localizes by second
countability of the source. No countability assumption on the target
is required.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [SecondCountableTopology M]

include hp

/-- There are at most countably many critical values. -/
theorem countable_criticalValues_curve :
    (p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)}).Countable := by
  let S : Set M := {x | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)}
  change (p '' S).Countable
  apply countable_image_of_locally
  intro a ha
  let W : Set M := (chartAt E a).source ∩ p ⁻¹' (chartAt ℂ (p a)).source
  have hW : IsOpen W := (chartAt E a).open_source.inter ((chartAt ℂ (p a)).open_source.preimage hp.continuous)
  have haW : a ∈ W := ⟨mem_chart_source E a, mem_chart_source ℂ (p a)⟩
  refine ⟨W, hW.mem_nhds haW, ?_⟩
  let T : Set E := chartAt E a '' (S ∩ W)
  have hA : AnalyticOnNhd ℂ (chartAt ℂ (p a) ∘ p ∘ (chartAt E a).symm) T := by
    rintro z ⟨y, ⟨hyS, hyW⟩, rfl⟩
    apply analyticAt_curveChart hp a (p a) ((chartAt E a).map_source hyW.1)
    rw [(chartAt E a).left_inv hyW.1]
    exact hyW.2
  have hC : ∀ z ∈ T, fderiv ℂ (chartAt ℂ (p a) ∘ p ∘ (chartAt E a).symm) z = 0 := by
    rintro z ⟨y, ⟨hyS, hyW⟩, rfl⟩
    apply fderiv_curveChart_eq_zero hp a (p a) ((chartAt E a).map_source hyW.1)
    · rw [(chartAt E a).left_inv hyW.1]
      exact hyW.2
    · rw [(chartAt E a).left_inv hyW.1]
      exact hyS
  have hcount := countable_image_of_fderiv_eq_zero hA hC
  apply (hcount.image (chartAt ℂ (p a)).symm).mono
  rintro z ⟨y, ⟨hyS, hyW⟩, rfl⟩
  refine ⟨chartAt ℂ (p a) (p y), ?_, (chartAt ℂ (p a)).left_inv hyW.2⟩
  refine ⟨chartAt E a y, ⟨y, ⟨hyS, hyW⟩, rfl⟩, ?_⟩
  simp only [Function.comp_apply, (chartAt E a).left_inv hyW.1]

/-- Values outside the image count as regular. -/
theorem dense_regularValues_curve :
    Dense {y : B | ∀ x, p x = y → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)} := by
  let C : Set B := p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)}
  have hC : C.Countable := countable_criticalValues_curve hp
  apply dense_iff_inter_open.mpr
  intro O hO ⟨b, hb⟩
  let W : Set B := O ∩ (chartAt ℂ b).source
  have hW : IsOpen W := hO.inter (chartAt ℂ b).open_source
  have hbW : b ∈ W := ⟨hb, mem_chart_source ℂ b⟩
  have hIm : IsOpen (chartAt ℂ b '' W) := (chartAt ℂ b).isOpen_image_of_subset_source hW inter_subset_right
  have hnon : (chartAt ℂ b '' W).Nonempty := ⟨chartAt ℂ b b, b, hbW, rfl⟩
  obtain ⟨z, hzW, hzbad⟩ := (Set.Countable.dense_compl ℂ (hC.image (chartAt ℂ b))).inter_open_nonempty _ hIm hnon
  obtain ⟨y, hyW, rfl⟩ := hzW
  refine ⟨y, hyW.1, ?_⟩
  intro x hxy
  by_contra hx
  exact hzbad ⟨y, ⟨x, hx, hxy⟩, rfl⟩

end ComplexGeometry
