module

import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import ComplexGeometry.Manifold.Canonical.Section.PowerOperations
import ComplexGeometry.Manifold.Canonical.Ring.Torsion

/-!
# The identity theorem for canonical powers

The preferred coefficients can jump at chart changes. Their zero sets are
intrinsic, so the analytic identity theorem in fixed frames gives unique
continuation and cancellation. Compactness is needed only for the final
criterion involving opposite powers.
-/

public section

open Function Module Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] {m n : ℤ} {f g : M → ℂ}

omit [FiniteDimensional ℂ E] in
theorem isOpen_nonzero_canonicalPower (hf : f ∈ canonicalPower E M m) :
    IsOpen {x | f x ≠ 0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hc := (mem_canonicalPower_iff.mp hf x).continuousOn.continuousAt
    ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  have hn : powerCoeff E m f x x ≠ 0 := by simpa using hx
  have he : ∀ᶠ y in 𝓝 x, powerCoeff E m f x y ≠ 0 := hc.eventually_ne hn
  filter_upwards [he, (chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy hys
  exact (powerCoeff_eq_zero_iff m f hys).not.mp hy

private theorem local_zero_propagation (hf : f ∈ canonicalPower E M m) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ y ∈ U, f =ᶠ[𝓝 y] 0 → f =ᶠ[𝓝 p] 0 := by
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source E p
  have hp' : e p ∈ e.target := e.map_source hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) hp'
  let B := Metric.ball (e p) r
  let U := e.source ∩ e ⁻¹' B
  have hU : IsOpen U := e.isOpen_inter_preimage Metric.isOpen_ball
  have hpU : p ∈ U := ⟨hp, Metric.mem_ball_self hr⟩
  have hcomp : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞
      (powerCoeff E m f p ∘ e.symm) B := by
    apply (mem_canonicalPower_iff.mp hf p).comp
      (contMDiffOn_chart_symm.mono hball)
    intro z hz
    exact e.map_target (hball hz)
  have han : AnalyticOnNhd ℂ (powerCoeff E m f p ∘ e.symm) B :=
    (hcomp.contDiffOn.differentiableOn (by simp)).analyticOnNhd_of_finiteDimensional
      Metric.isOpen_ball
  refine ⟨U, hU, hpU, ?_⟩
  intro y hy hyzero
  have heys : e y ∈ e.target := e.map_source hy.1
  have hz : (powerCoeff E m f p ∘ e.symm) =ᶠ[𝓝 (e y)] 0 := by
    have ht := hyzero.comp_tendsto (by
      simpa [e.left_inv hy.1] using (e.continuousAt_symm heys).tendsto)
    filter_upwards [ht] with z hz
    simp only [Function.comp_apply, Pi.zero_apply] at hz ⊢
    simp [powerCoeff, hz]
  have heq : EqOn (powerCoeff E m f p ∘ e.symm) (0 : E → ℂ) B :=
    han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected hy.2 hz
  filter_upwards [hU.mem_nhds hpU] with z hz
  have hz' := heq hz.2
  have hfz : powerCoeff E m f p z = 0 := by
    simpa only [Function.comp_apply, e.left_inv hz.1, Pi.zero_apply] using hz'
  exact (powerCoeff_eq_zero_iff m f hz.1).mp hfz

variable [PreconnectedSpace M]

theorem canonicalPower_eq_zero_of_eventuallyEq (hf : f ∈ canonicalPower E M m)
    {x : M} (hx : f =ᶠ[𝓝 x] 0) : f = 0 := by
  let Z : Set M := interior {y | f y = 0}
  have hZo : IsOpen Z := isOpen_interior
  have hZc : IsClosed Z := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨U, hU, hpU, hprop⟩ := local_zero_propagation hf p
    apply Filter.mem_of_superset (hU.mem_nhds hpU)
    intro y hy hyZ
    apply hp
    apply mem_interior_iff_mem_nhds.mpr
    exact hprop y hy (mem_interior_iff_mem_nhds.mp hyZ)
  have hxZ : x ∈ Z := mem_interior_iff_mem_nhds.mpr hx
  have hZ : Z = univ := (show IsClopen Z from ⟨hZc, hZo⟩).eq_univ ⟨x, hxZ⟩
  funext y
  exact interior_subset (hZ ▸ mem_univ y)

theorem dense_nonzero_canonicalPower (hf : f ∈ canonicalPower E M m) (hf0 : f ≠ 0) :
    Dense {x | f x ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U hU ⟨x, hx⟩
  by_contra hn
  have he : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    by_contra hne
    exact hn ⟨y, hy, hne⟩
  exact hf0 (canonicalPower_eq_zero_of_eventuallyEq hf he)

theorem mul_ne_zero_canonicalPower (hf : f ∈ canonicalPower E M m)
    (hg : g ∈ canonicalPower E M n) (hf0 : f ≠ 0) (hg0 : g ≠ 0) : f * g ≠ 0 := by
  intro hfg
  have hd := dense_nonzero_canonicalPower hf hf0
  have ho := isOpen_nonzero_canonicalPower hg
  have hn : {x | g x ≠ 0}.Nonempty := by
    by_contra h
    apply hg0
    funext x
    by_contra hx
    exact h ⟨x, hx⟩
  obtain ⟨x, hxg, hxf⟩ := hd.inter_open_nonempty _ ho hn
  apply (mul_ne_zero hxf hxg)
  exact congrFun hfg x

/-- Multiplication by any nonzero section is injective in every degree. -/
theorem mul_left_cancel_canonicalPower {h : M → ℂ}
    (hf : f ∈ canonicalPower E M m) (hf0 : f ≠ 0)
    (hg : g ∈ canonicalPower E M n) (hh : h ∈ canonicalPower E M n)
    (he : f * g = f * h) : g = h := by
  have hsub : f * (g - h) = 0 := by
    rw [mul_sub, he, sub_self]
  have hzero : g - h = 0 := by
    by_contra hne
    exact mul_ne_zero_canonicalPower hf (Submodule.sub_mem _ hg hh) hf0 hne hsub
  exact sub_eq_zero.mp hzero

/-- A section and a dual section, both nonzero, give a frame on a compact
connected base. No torsion hypothesis is required. -/
theorem mem_trivialDegrees_iff_opposite_ne_bot [CompactSpace M] [Nonempty M] :
    m ∈ trivialDegrees E M ↔
      canonicalPower E M m ≠ ⊥ ∧ canonicalPower E M (-m) ≠ ⊥ := by
  constructor
  · intro hm
    obtain ⟨f, hf, hn⟩ := mem_trivialDegrees_iff.mp hm
    have hfn : f ≠ 0 := by
      obtain ⟨x⟩ := ‹Nonempty M›
      intro he
      exact hn x (congrFun he x)
    have hn' : ∀ x, f⁻¹ x ≠ 0 := fun x ↦ inv_ne_zero (hn x)
    have hfin : f⁻¹ ∈ canonicalPower E M (-m) := inv_mem_canonicalPower hf hn
    have hfin0 : f⁻¹ ≠ 0 := by
      obtain ⟨x⟩ := ‹Nonempty M›
      intro he
      exact hn' x (congrFun he x)
    exact ⟨fun h ↦ hfn ((Submodule.eq_bot_iff _).mp h f hf),
      fun h ↦ hfin0 ((Submodule.eq_bot_iff _).mp h f⁻¹ hfin)⟩
  · rintro ⟨hm, hneg⟩
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneg
    have hprod : f * g ≠ 0 := mul_ne_zero_canonicalPower hf hg hf0 hg0
    have hmem : f * g ∈ canonicalPower E M 0 := by
      simpa using mul_mem_canonicalPower hf hg
    obtain ⟨c, hc⟩ := eq_const_of_mem_canonicalPower_zero hmem
    have hc0 : c ≠ 0 := by
      intro hz
      apply hprod
      rw [hc, hz]
      rfl
    apply mem_trivialDegrees_iff.mpr
    refine ⟨f, hf, fun x hx ↦ ?_⟩
    apply hc0
    have h := congrFun hc x
    simpa [hx] using h.symm

end ComplexGeometry
