module

public import ComplexGeometry.Analysis.Gluing.Charts.ParametricCharts
import ComplexGeometry.Analysis.Cauchy.ParameterDivision
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Equations for differences of sections on nearby fibers

Differencing the coefficients at fixed vertical coordinates introduces
one extra term on an overlap. It is the parameter derivative of a
change of coordinates and frame applied to the central section.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace ComplexGeometry.ParametricCharts

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {P : ParametricCharts ι F}
  {t : ℂ} {l : Ultrafilter ℂ} {f : ℂ → ι → F → ℂ} {d : ι → ι → F → ℂ}

theorem approximates_of_sectionAt (hl : (l : Filter ℂ) ≤ 𝓝 t)
    (h : ∀ᶠ s in (l : Filter ℂ), P.SectionAt s (f s)) :
    P.Approximates l t f 0 := by
  refine ⟨h.mono (fun _ hs ↦ hs.1), ?_⟩
  intro i j x hx ho y hy hm
  have ht := hy.prodMk_nhds (tendsto_id.mono_right hl)
  apply tendsto_const_nhds.congr'
  filter_upwards [h, hm, ht.eventually ((P.isOpen_overlap i j).eventually_mem ho)] with s hs hy' h'
  exact (hs.2 i j (y s) hy' h').symm

theorem Approximates.mul_zero (h : P.Approximates l t f d)
    {c : ℂ → ℂ} (hc : Tendsto c l (𝓝 0)) :
    P.Approximates l t (fun s i x ↦ c s * f s i x) 0 := by
  refine ⟨h.1.mono (fun s hs i x hx ↦ analyticAt_const.mul (hs i x hx)), ?_⟩
  intro i j x hx ho y hy hm
  have he := hc.mul (h.2 i j x hx ho y hy hm)
  rw [zero_mul] at he
  apply he.congr'
  filter_upwards with s
  unfold error
  ring

/-- Difference quotient at fixed vertical coordinates. -/
def slopeAt (f : ℂ → ι → F → ℂ) (t s : ℂ) (i : ι) (x : F) : ℂ :=
  (f s i x - f t i x) / (s - t)

/-- Read a fixed section at the coordinates corresponding to varying
parameter values. The section itself stays on the central slice. -/
def change (P : ParametricCharts ι F) (g : ι → F → ℂ) (i j : ι) (z : F × ℂ) : ℂ :=
  P.factor i j z * g j (P.coord i j z)

/-- The inhomogeneous term in the limiting equations. -/
def changeDerivative (P : ParametricCharts ι F) (t : ℂ) (g : ι → F → ℂ)
    (i j : ι) (x : F) : ℂ :=
  deriv (fun s ↦ P.change g i j (x, s)) t

theorem error_slopeAt {s : ℂ} (hs : P.SectionAt s (f s)) (ht : P.SectionAt t (f t))
    {i j : ι} {x : F} (hx : x ∈ P.K i)
    (h₁ : (x, s) ∈ P.overlap i j) (h₀ : (x, t) ∈ P.overlap i j) :
    P.error s (slopeAt f t s) i j x =
      (P.change (f t) i j (x, s) - P.change (f t) i j (x, t)) / (s - t) := by
  have es := hs.2 i j x hx h₁
  have et := ht.2 i j x hx h₀
  unfold error at es et ⊢
  unfold slopeAt change
  rw [sub_eq_zero.mp es, sub_eq_zero.mp et]
  ring

theorem approximates_slopeAt [FiniteDimensional ℂ F] (hl : (l : Filter ℂ) ≤ 𝓝[≠] t)
    (h : ∀ᶠ s in 𝓝 t, P.SectionAt s (f s)) :
    P.Approximates l t (slopeAt f t) (P.changeDerivative t (f t)) := by
  have hs := h.filter_mono (hl.trans nhdsWithin_le_nhds)
  have ht := h.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hs] with s hs i x hx
    exact ((hs.1 i x hx).sub (ht.1 i x hx)).div_const
  intro i j x hx ho y hy hm
  have ha : AnalyticAt ℂ (P.change (f t) i j) (x, t) :=
    (P.analytic_factor i j _ ho).mul
      ((ht.1 j _ (interior_subset (P.mem_interior i j _ ho))).comp (P.analytic_coord i j _ ho))
  have h₁ := hy.prodMk_nhds (tendsto_id.mono_right (hl.trans nhdsWithin_le_nhds))
  have h₀ := hy.prodMk_nhds (tendsto_const_nhds (x := t))
  have hh := (analyticAt_dslope_snd ha).continuousAt.tendsto.comp h₁
  rw [dslope_same] at hh
  have hne : ∀ᶠ s in (l : Filter ℂ), s ≠ t := hl self_mem_nhdsWithin
  apply hh.congr'
  filter_upwards [hs, hm, hne, h₁.eventually ((P.isOpen_overlap i j).eventually_mem ho),
    h₀.eventually ((P.isOpen_overlap i j).eventually_mem ho)] with s hs hy hne h1 h0
  change dslope (fun z ↦ P.change (f t) i j (y s, z)) t s = _
  rw [error_slopeAt hs ht hy h1 h0, dslope_of_ne _ hne, slope_def_module, smul_eq_mul,
    div_eq_inv_mul]

end ComplexGeometry.ParametricCharts
