module

import ComplexGeometry.Analysis.Gluing.Charts.ChartEstimate
import ComplexGeometry.Analysis.Cauchy.ParameterDerivative
public import ComplexGeometry.Analysis.Gluing.Charts.ChartEquations
public import ComplexGeometry.Analysis.Gluing.Charts.ChartLimit
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Holomorphic dependence of a normalized family

All limiting systems of difference quotients have the same
inhomogeneous term. Their difference is a homogeneous solution
vanishing at the normalizing point, hence is zero on every interior.
-/

public section

open Filter Set
open scoped Topology

namespace ComplexGeometry.ParametricCharts

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {P : ParametricCharts ι F}
  {t : ℂ} {l : Ultrafilter ℂ} {f : ℂ → ι → F → ℂ} {d : ι → ι → F → ℂ}
  [Finite ι] [FiniteDimensional ℂ F] {k : ι} {a : F}

theorem Separates.exists_limit_slopeAt (he : P.Separates t k a)
    (ha : a ∈ interior (P.K k)) (hcover : P.Covers t)
    (h : ∀ᶠ s in 𝓝 t, P.SectionAt s (f s) ∧ f s k a = 1)
    (hl : (l : Filter ℂ) ≤ 𝓝[≠] t) :
    ∃ g, P.Solves t (P.changeDerivative t (f t)) g ∧ g k a = 0 ∧
      P.Converges l (slopeAt f t) g := by
  have hq := approximates_slopeAt hl (h.mono fun _ hs ↦ hs.1)
  have hl' := hl.trans nhdsWithin_le_nhds
  have hz : ∀ᶠ s in (l : Filter ℂ), slopeAt f t s k a = 0 := by
    filter_upwards [h.filter_mono hl'] with s hs
    simp [slopeAt, hs.2, h.self_of_nhds.2]
  obtain ⟨C, hb⟩ := he.bounded_of_zero ha hl' hcover hq hz
  obtain ⟨g, hg, hc⟩ := hq.exists_limit hl' (C := C) hb
  refine ⟨g, hg, tendsto_nhds_unique (hc.point ha) ?_, hc⟩
  exact tendsto_const_nhds.congr' (hz.mono fun _ hs ↦ hs.symm)

theorem Separates.tendsto_slopeAt (he : P.Separates t k a)
    (ha : a ∈ interior (P.K k)) (hcover : P.Covers t)
    (h : ∀ᶠ s in 𝓝 t, P.SectionAt s (f s) ∧ f s k a = 1) :
    ∃ g, P.Solves t (P.changeDerivative t (f t)) g ∧ g k a = 0 ∧
      ∀ i, ∀ x ∈ interior (P.K i), Tendsto (fun p : ℂ × F ↦ slopeAt f t p.1 i p.2)
        ((𝓝[≠] t) ×ˢ 𝓝 x) (𝓝 (g i x)) := by
  obtain ⟨g, hg, hg0, _⟩ := he.exists_limit_slopeAt ha hcover h (Ultrafilter.of_le (𝓝[≠] t))
  refine ⟨g, hg, hg0, ?_⟩
  intro i x hx
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro L hL
  have hfst : Tendsto (Prod.fst : ℂ × F → ℂ) (L : Filter (ℂ × F)) (𝓝[≠] t) :=
    (tendsto_fst (f := 𝓝[≠] t) (g := 𝓝 x)).mono_left hL
  have hsnd : Tendsto (Prod.snd : ℂ × F → F) (L : Filter (ℂ × F)) (𝓝 x) :=
    (tendsto_snd (f := 𝓝[≠] t) (g := 𝓝 x)).mono_left hL
  obtain ⟨u, hu, hu0, hc⟩ := he.exists_limit_slopeAt ha hcover h (l := L.map Prod.fst) hfst
  rw [he.eq_of_solves hg hu (hg0.trans hu0.symm) i x hx]
  have hfst' : Tendsto Prod.fst (L : Filter (ℂ × F)) (L.map Prod.fst : Ultrafilter ℂ) := le_rfl
  exact (hc i x hx).comp (hfst'.prodMk hsnd)

/-- No continuity in the parameter is assumed. -/
theorem Separates.differentiableAt (he : P.Separates t k a)
    (ha : a ∈ interior (P.K k)) (hcover : P.Covers t)
    (h : ∀ᶠ s in 𝓝 t, P.SectionAt s (f s) ∧ f s k a = 1)
    {i : ι} {x : F} (hx : x ∈ interior (P.K i)) :
    DifferentiableAt ℂ (fun z : F × ℂ ↦ f z.2 i z.1) (x, t) := by
  obtain ⟨g, _, _, hg⟩ := he.tendsto_slopeAt ha hcover h
  exact differentiableAt_of_parameter_slope (f := fun y s ↦ f s i y)
    (h.self_of_nhds.1.1 i x (interior_subset hx)).differentiableAt (hg i x hx)

/-- A family normalized at one fixed point of a chart is jointly
analytic wherever the covering and separation conditions hold locally. -/
theorem analyticAt_of_normalized (ha : a ∈ interior (P.K k))
    (h : ∀ᶠ s in 𝓝 t, P.Covers s ∧ P.Separates s k a ∧ P.SectionAt s (f s) ∧ f s k a = 1)
    {i : ι} {x : F} (hx : x ∈ interior (P.K i)) :
    AnalyticAt ℂ (fun z : F × ℂ ↦ f z.2 i z.1) (x, t) := by
  let g := fun z : F × ℂ ↦ f z.2 i z.1
  apply DifferentiableOn.analyticAt_of_finiteDimensional (s := {z | DifferentiableAt ℂ g z})
    (fun _ hz ↦ (show DifferentiableAt ℂ g _ from hz).differentiableWithinAt)
  rw [nhds_prod_eq]
  filter_upwards [(isOpen_interior.eventually_mem hx).prod_mk (eventually_eventually_nhds.mpr h)]
    with ⟨y, s⟩ hs
  have hc := hs.2.self_of_nhds
  exact hc.2.1.differentiableAt ha hc.1 (hs.2.mono fun _ hs' ↦ hs'.2.2) hs.1

/-- Construct a normalized family from fiberwise existence. For the
separation test at a nearby parameter we may use a normalized section
at that parameter, whose existence is first proved by compactness. -/
theorem Separates.exists_analytic_family (he : P.Separates t k a)
    (ha : a ∈ interior (P.K k))
    (hcover : ∀ᶠ s in 𝓝 t, P.Covers s)
    (hsec : ∀ᶠ s in 𝓝 t, ∃ f, P.SectionAt s f ∧ ∃ i, ∃ x ∈ P.K i, f i x ≠ 0)
    (hsep : ∀ᶠ s in 𝓝 t, ∀ g, P.SectionAt s g → g k a = 1 → P.Separates s k a) :
    ∃ f : ℂ → ι → F → ℂ, ∀ᶠ s in 𝓝 t, P.SectionAt s (f s) ∧ f s k a = 1 ∧
      ∀ i, ∀ x ∈ interior (P.K i), AnalyticAt ℂ (fun z : F × ℂ ↦ f z.2 i z.1) (x, s) := by
  obtain ⟨U, hU, hu⟩ := eventually_iff_exists_mem.mp
    (he.eventually_exists_sectionAt ha hcover.self_of_nhds hsec)
  choose! u hq hnorm using hu
  have h : ∀ᶠ s in 𝓝 t, P.Covers s ∧ P.Separates s k a ∧ P.SectionAt s (u s) ∧ u s k a = 1 := by
    filter_upwards [hU, hcover, hsep] with s hs hc he'
    exact ⟨hc, he' (u s) (hq s hs) (hnorm s hs), hq s hs, hnorm s hs⟩
  refine ⟨u, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr h] with s hs
  exact ⟨hs.self_of_nhds.2.2.1, hs.self_of_nhds.2.2.2,
    fun _ _ hx ↦ analyticAt_of_normalized ha hs hx⟩

end ComplexGeometry.ParametricCharts
