module

import ComplexGeometry.Analysis.Hypersurface.Path.ZeroSetPaths
import ComplexGeometry.Fibration.Connected.FiberTrace
public import ComplexGeometry.AnalyticSet.Basic
public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement

/-!
# Local path connectivity of analytic sets, including singular fibers
-/

public section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [ChartedSpace E X] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F]

theorem eventually_joinedIn_of_chart_equation {S : Set X} {x : X} (hx : x ∈ S)
    {g : E → F} (hg : AnalyticAt ℂ g (chartAt E x x))
    (hh : ∀ᶠ y in 𝓝 x, y ∈ S ↔ g (chartAt E x y) = 0) {V : Set X} (hv : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, y ∈ S → JoinedIn (V ∩ S) x y := by
  let e := chartAt E x
  have he : x ∈ e.source := mem_chart_source E x
  have h₀ : g (e x) = 0 := hh.self_of_nhds.mp hx
  have ht := e.map_source he
  have hs : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv he] using (e.continuousAt_symm ht).tendsto
  let W := {z ∈ e.target | e.symm z ∈ V ∧ (e.symm z ∈ S ↔ g z = 0)}
  have hw : W ∈ 𝓝 (e x) := by
    filter_upwards [e.open_target.mem_nhds ht, hs hv, hs.eventually hh] with z hz hz' heq
    exact ⟨hz,hz',by simpa only [show chartAt E x = e by rfl, e.right_inv hz] using heq⟩
  have hp := eventually_joinedIn_zero_set hg h₀ hw
  filter_upwards [e.open_source.mem_nhds he, hh, (e.continuousAt he).eventually hp]
    with y hy hy' hp'
  intro hyS
  have hj := (hp' (hy'.mp hyS)).map
    (e.continuousOn_invFun.mono (fun z hz ↦ hz.1.1))
  change JoinedIn _ (e.symm (e x)) (e.symm (e y)) at hj
  rw [e.left_inv he, e.left_inv hy] at hj
  apply hj.mono
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨hz.1.2.1,hz.1.2.2.mpr hz.2⟩

/-- Local analytic equations in charts suffice. There need not be a
single map on the whole space whose vanishing defines the subset. -/
theorem locallyPathConnectedSpace_of_analytic_equations {S : Set X}
    (h : ∀ x ∈ S, ∃ g : E → F, AnalyticAt ℂ g (chartAt E x x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ S ↔ g (chartAt E x y) = 0) :
    LocallyPathConnectedSpace S := by
  apply locallyPathConnectedSpace_of_eventually_joinedIn
  intro x hx V hv
  obtain ⟨g,hg,hh⟩ := h x hx
  exact eventually_joinedIn_of_chart_equation hx hg hh hv

theorem IsAnalyticSubset.locallyPathConnectedSpace [IsManifold 𝓘(ℂ,E) ∞ X]
    {S : Set X} (h : IsAnalyticSubset E S) : LocallyPathConnectedSpace S := by
  apply locallyPathConnectedSpace_of_eventually_joinedIn
  intro x hx V hv
  obtain ⟨n,g,hg,he⟩ := h.chart_equations x
  have ha : AnalyticAt ℂ (fun z i ↦ g i z) (chartAt E x x) := AnalyticAt.pi hg
  apply eventually_joinedIn_of_chart_equation hx ha _ hv
  filter_upwards [he] with y hy
  exact hy.trans (show (∀ i, g i (chartAt E x y) = 0) ↔ _ from funext_iff.symm)

theorem IsAnalyticComplement.locallyPathConnectedSpace_compl {U : Opens X}
    (h : IsAnalyticComplement E F U) : LocallyPathConnectedSpace ((U : Set X)ᶜ : Set X) := by
  apply locallyPathConnectedSpace_of_analytic_equations (E := E) (F := F)
  intro x hx
  obtain ⟨g,hg,he⟩ := h x hx
  refine ⟨g,hg,?_⟩
  filter_upwards [he] with y hy
  exact (not_congr hy).trans not_not

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ, E) ∞ X] [IsManifold 𝓘(ℂ) ∞ B] {p : X → B}

theorem locallyPathConnectedSpace_fiber_curve
    (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B) :
    LocallyPathConnectedSpace (p ⁻¹' {b}) := by
  apply locallyPathConnectedSpace_of_analytic_equations (E := E) (F := ℂ)
  rintro x (rfl : p x = b)
  exact exists_analytic_fiber_equation hp x

end ComplexGeometry
