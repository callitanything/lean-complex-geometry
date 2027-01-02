module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# One-forms defined by local holomorphic primitives
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {x : X} {f : X → ℂ} {α : X → E →L[ℂ] ℂ}

namespace holomorphicOneForms

theorem contMDiffAt_chartCovector_mvfderiv (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ (chartCovector (mvfderiv 𝓘(ℂ,E) f) x) x := by
  apply (hf.mfderiv_const (m := ∞) (by simp)).congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  rw [inTangentCoordinates_eq id f (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f) hy (by simp)]
  ext v
  exact (tangentCoordChange_self (I := 𝓘(ℂ)) (mem_extChartAt_source (f y))
    (v := mvfderiv 𝓘(ℂ,E) f y (tangentCoordChange 𝓘(ℂ,E) x y y v))).symm

theorem of_local_primitive (h : ∀ x, ∃ f : X → ℂ,
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧ α =ᶠ[𝓝 x] mvfderiv 𝓘(ℂ,E) f) :
    α ∈ holomorphicOneForms E X := by
  intro x
  obtain ⟨f,hf,he⟩ := h x
  apply (contMDiffAt_chartCovector_mvfderiv hf).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  unfold chartCovector
  rw [hy]

theorem of_primitive (h : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f) :
    (mvfderiv 𝓘(ℂ,E) f : X → E →L[ℂ] ℂ) ∈ holomorphicOneForms E X :=
  of_local_primitive fun x ↦ ⟨f,h x,EventuallyEq.rfl⟩

end holomorphicOneForms

end ComplexGeometry
