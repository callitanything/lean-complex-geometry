module

public import ComplexGeometry.Manifold.HolomorphicFunction
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Representing holomorphic functions in local coordinates
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem exists_local_representative {U : Opens M} (s : HolomorphicFunction E U) :
    ∃ f : M → ℂ, (∀ x : U, f x = s x) ∧ ∀ x ∈ U, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x := by
  let f := Function.extend (Subtype.val : U → M) s (fun _ ↦ 0)
  have he (x : U) : f x = s x := Subtype.val_injective.extend_apply _ _ x
  refine ⟨f, he, fun x hx ↦ ?_⟩
  apply (contMDiffAt_subtype_iff (f := f) (x := (⟨x,hx⟩ : U))).mp
  exact (s.contMDiff ⟨x,hx⟩).congr_of_eventuallyEq (Eventually.of_forall he)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F] {f : M → F} {x : M}

/-- The analytic germ in any chart containing the point determines the
usual smooth complex germ and conversely. -/
theorem analyticAt_symm_chart_iff (a : M) (ha : x ∈ (chartAt E a).source) :
    AnalyticAt ℂ (f ∘ (chartAt E a).symm) (chartAt E a x) ↔
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x := by
  let e := chartAt E a
  have hz : e x ∈ e.target := e.map_source ha
  have hinv : e.symm (e x) = x := e.left_inv ha
  have hs : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ e.symm (e x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a) hz
  have ht : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas a) ha
  constructor
  · intro h
    have hc := h.contDiffAt.contMDiffAt.comp x ht
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds ha] with y hy
    change f y = f (e.symm (e y))
    rw [e.left_inv hy]
  · intro h
    have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ (f ∘ e.symm) (e x) := by
      apply ContMDiffAt.comp _ _ hs
      simpa only [hinv] using h
    have hd : ContDiffAt ℂ 1 (f ∘ e.symm) (e x) := hc.contDiffAt.of_le (by simp)
    obtain ⟨V, hV, hdiff⟩ := hd.contDiffOn le_rfl (by simp)
    exact (hdiff.differentiableOn (by simp)).analyticAt_of_finiteDimensional hV

end ComplexGeometry
