module

import ComplexGeometry.Manifold.Chart.ChartArea
import ComplexGeometry.Manifold.Germ.AnalyticChart
public import Mathlib.Topology.UrysohnsLemma
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Support for a local lift of a nonzero scalar differential
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [FiniteDimensional ℂ E]
  {x : X} {f : X → ℂ} {U : Set X}

theorem exists_nonnegative_lift_weight (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hd : modelDifferential E ℂ f x ≠ 0) (hU : U ∈ 𝓝 x) :
    ∃ (v : E) (ρ : X → ℝ), Continuous ρ ∧ ρ x = 1 ∧ (∀ y, 0 ≤ ρ y) ∧
      ∀ y ∈ tsupport ρ, y ∈ U ∧ y ∈ (chartAt E x).source ∧
        chartDifferential E ℂ f x y v ≠ 0 ∧
        ContinuousAt (fun z ↦ chartDifferential E ℂ f x z v) y := by
  have hs := LinearMap.surjective_iff_ne_zero.mpr hd
  obtain ⟨v,hv⟩ := hs 1
  have hv' : chartDifferential E ℂ f x x v ≠ 0 := by
    rw [chartDifferential_at_center,hv]
    exact one_ne_zero
  have ht := contMDiffAt_chartDifferential hf v
  have he := (ht.continuousAt.eventually_ne hv').and
    ((eventually_contMDiffAt_scalar ht).mono fun _ h ↦ h.continuousAt)
  obtain ⟨S,hS,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hU
    (inter_mem ((chartAt E x).open_source.mem_nhds (mem_chart_source E x)) he))
  obtain ⟨ρ,hρ,h₀,h₁⟩ := exists_tsupport_one_of_isOpen_isClosed ho
    isClosed_closure.isCompact (isClosed_singleton (x := x)) (singleton_subset_iff.mpr hx)
  exact ⟨v,ρ,ρ.continuous,h₀ (mem_singleton _),fun y ↦ (h₁ y).1,fun _ hy ↦ hS (hρ hy)⟩

end ComplexGeometry
