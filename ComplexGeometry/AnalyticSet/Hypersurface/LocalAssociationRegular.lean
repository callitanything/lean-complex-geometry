module

public import ComplexGeometry.AnalyticSet.Hypersurface.LocalAssociation
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Regularity of local multipliers

A function smooth at a point is continuous at every point in a neighborhood.
For locally associated functions, the multiplier at a point is smooth on a
neighborhood when the first function has a dense nonzero locus there.
-/

public section
open Filter Set TopologicalSpace Function
open scoped ContDiff Manifold Topology
namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {u f g : M → ℂ} {x : M}

/-- A function smooth at a point is continuous at all points in a neighborhood. -/
theorem eventually_continuousAt_of_contMDiffAt_scalar
    (hu : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u x) :
    ∀ᶠ y in 𝓝 x, ContinuousAt u y := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have hc : ContDiffAt ℂ ∞ (u ∘ e.symm) (e x) := by
    have h := contMDiffAt_iff_source.mp hu
    simp only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ] at h
    have h := h.contDiffAt
    simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_comp, comp_id] using h
  have he := (hc.of_le (show (0 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [(e.continuousAt hx).tendsto.eventually he, e.open_source.mem_nhds hx] with y hy hyE
  have hcy : ContinuousAt (u ∘ e.symm ∘ e) y := hy.continuousAt.comp (e.continuousAt hyE)
  apply hcy.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hyE] with z hz
  simp only [Function.comp_apply, e.left_inv hz]

/-- On an open set where two functions are locally associated and the first
has dense nonzero locus, a local multiplier is smooth on a neighborhood. -/
theorem LocallyAssociatedAt.eventually_regular_multiplier {V : Set M} (hV : IsOpen V) (hx : x ∈ V)
    (hf : ∀ y ∈ V, ∃ᶠ z in 𝓝 y, f z ≠ 0)
    (hall : ∀ y ∈ V, LocallyAssociatedAt E f g y)
    (hu : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u x)
    (he : ∀ᶠ z in 𝓝 x, g z = u z * f z) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u y := by
  filter_upwards [hV.mem_nhds hx, (eventually_continuousAt_of_contMDiffAt_scalar hu).eventually_nhds,
    he.eventually_nhds] with y hy huc hue
  obtain ⟨v,hv,_,hve⟩ := hall y hy
  apply hv.congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hy, huc, hue.eventually_nhds,
    eventually_continuousAt_of_contMDiffAt_scalar hv, hve.eventually_nhds] with
    z hz hucz huez hvcz hvez
  exact LocallyAssociatedAt.unique_value (hf z hz) hucz hvcz huez hvez

end ComplexGeometry
