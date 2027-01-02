module

public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.Curve.Chart.CurveCharts
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Connected.TotallyDisconnected
import ComplexGeometry.Topology.Connectedness.TraceConnected

/-!
# Removing a closed discrete set of fibers of a holomorphic map
-/

public section

open Function Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ∞ X] [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ, ℂ) ∞ B] {f : X → B}

/-- In the source chart there is an analytic equation for a fiber. -/
theorem exists_analytic_fiber_equation (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ f) (x : X) :
    ∃ g : E → ℂ, AnalyticAt ℂ g (chartAt E x x) ∧
      ∀ᶠ y in 𝓝 x, f y = f x ↔ g (chartAt E x y) = 0 := by
  let e := chartAt E x
  let d := chartAt ℂ (f x)
  have he : x ∈ e.source := mem_chart_source E x
  have hd : f x ∈ d.source := mem_chart_source ℂ _
  let k := d ∘ f ∘ e.symm
  have ha : AnalyticAt ℂ k (e x) :=
    analyticAt_curveChart hf x (f x) (e.map_source he) (by
      change f (e.symm (e x)) ∈ d.source
      rwa [e.left_inv he])
  refine ⟨fun t ↦ k t - d (f x), ha.sub analyticAt_const, ?_⟩
  filter_upwards [e.open_source.mem_nhds he,
    hf.continuous.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hd)] with y hy hy'
  change f y = f x ↔ d (f (e.symm (e y))) - d (f x) = 0
  rw [e.left_inv hy, sub_eq_zero]
  exact ⟨fun h ↦ congrArg d h, fun h ↦ d.injOn hy' hd h⟩

/-- The deleted fibers may have arbitrary singularities and multiplicities. -/
theorem isAnalyticComplement_fiberTube (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ f)
    {V : Opens B} (hd : IsDiscrete (V : Set B)ᶜ) :
    IsAnalyticComplement E ℂ (fiberTube hf.continuous V) := by
  intro x hx
  obtain ⟨A, ha, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd (f x) hx
  have hm : f x ∈ A := (show f x ∈ A ∩ (V : Set B)ᶜ by rw [he]; exact rfl).1
  obtain ⟨g, hg, heq⟩ := exists_analytic_fiber_equation hf x
  refine ⟨g, hg, ?_⟩
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (ha.mem_nhds hm),
    heq] with y hy hy'
  have hiff : f y ∈ (V : Set B)ᶜ ↔ f y = f x := by
    rw [← mem_singleton_iff, ← he]
    exact ⟨fun h ↦ ⟨hy, h⟩, And.right⟩
  exact not_iff_not.mp ((hiff.trans hy').trans not_not.symm)

theorem eq_const_of_curve_germ [T1Space B] [PreconnectedSpace X] (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ f)
    {x : X} {b : B} (heq : ∀ᶠ y in 𝓝 x, f y = b) : ∀ y, f y = b := by
  by_contra! hn
  obtain ⟨z, hz⟩ := hn
  let V : Opens B := ⟨{b}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hd : IsDiscrete (V : Set B)ᶜ := by
    rw [show (V : Set B) = {b}ᶜ from rfl, compl_compl]
    exact subsingleton_singleton.isDiscrete
  have hh := (isAnalyticComplement_fiberTube hf hd).dense ⟨z, hz⟩
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp (hh x) _ heq
  exact hy' hy

variable [ConnectedSpace X]

/-- Critical points and multiplicities of the deleted fibers are unrestricted. -/
theorem hasConnectedTrace_compl_fibers (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ f)
    (hn : ¬ ∀ x y, f x = f y) {S : Set B} (hc : IsClosed S) (hd : IsDiscrete S) :
    HasConnectedTrace (f ⁻¹' Sᶜ) := by
  let V : Opens B := ⟨Sᶜ, hc.isOpen_compl⟩
  have hd' : IsDiscrete (V : Set B)ᶜ := by
    rwa [show (V : Set B) = Sᶜ from rfl, compl_compl]
  apply (isAnalyticComplement_fiberTube hf hd').connectedTrace
  by_contra hh
  have hr : range f ⊆ S := by
    rintro _ ⟨z, rfl⟩
    exact of_not_not fun hz ↦ hh ⟨z, hz⟩
  have hs := (isPreconnected_range hf.continuous).isDiscrete_iff_subsingleton.mp (hd.mono hr)
  exact hn fun x y ↦ hs (mem_range_self x) (mem_range_self y)

theorem isPathConnected_compl_fibers (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ f)
    (hn : ¬ ∀ x y, f x = f y) {S : Set B} (hc : IsClosed S) (hd : IsDiscrete S) :
    IsPathConnected (f ⁻¹' Sᶜ) :=
  isPathConnected_iff_pathConnectedSpace.mpr (hasConnectedTrace_compl_fibers hf hn hc hd).pathConnected

end ComplexGeometry
