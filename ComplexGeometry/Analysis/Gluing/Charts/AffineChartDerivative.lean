module

public import ComplexGeometry.Analysis.Gluing.Charts.AffineChartLimit
import ComplexGeometry.Analysis.Cauchy.ParameterDerivative
public import ComplexGeometry.Analysis.Gluing.Charts.ChartEquations
import ComplexGeometry.Analysis.Cauchy.ParameterDivision

/-!
# Difference quotients for affine gluing

At a fixed vertical coordinate, the parameter derivative of the
transition applied to the central solution contains contributions
from the coordinate, the multiplier and the offset.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace ComplexGeometry.ParametricCharts

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (P : ParametricCharts ι F)

def affineChange (d : ι → ι → F × ℂ → ℂ) (g : ι → F → ℂ) (i j : ι) (z : F × ℂ) : ℂ :=
  P.change g i j z + d i j z

def affineDerivative (d : ι → ι → F × ℂ → ℂ) (t : ℂ) (g : ι → F → ℂ)
    (i j : ι) (x : F) : ℂ :=
  deriv (fun s ↦ P.affineChange d g i j (x,s)) t

variable {P} {s t : ℂ} {l : Ultrafilter ℂ} {f : ℂ → ι → F → ℂ}
  {d : ι → ι → F × ℂ → ℂ}

theorem error_slopeAt_affine (hs : P.AffineSectionAt d s (f s))
    (ht : P.AffineSectionAt d t (f t)) {i j : ι} {x : F} (hx : x ∈ P.K i)
    (h₁ : (x,s) ∈ P.overlap i j) (h₀ : (x,t) ∈ P.overlap i j) :
    P.error s (slopeAt f t s) i j x =
      (P.affineChange d (f t) i j (x,s) - P.affineChange d (f t) i j (x,t)) / (s - t) := by
  have es := hs.2 i j x hx h₁
  have et := ht.2 i j x hx h₀
  unfold affineChange
  rw [← es,← et]
  unfold error slopeAt change
  ring

variable [FiniteDimensional ℂ F]

theorem approximates_slopeAt_affine (hl : (l : Filter ℂ) ≤ 𝓝[≠] t)
    (hd : ∀ i j, AnalyticOnNhd ℂ (d i j) (P.overlap i j))
    (h : ∀ᶠ s in 𝓝 t, P.AffineSectionAt d s (f s)) :
    P.Approximates l t (slopeAt f t) (P.affineDerivative d t (f t)) := by
  have hl' := hl.trans nhdsWithin_le_nhds
  have hs := h.filter_mono hl'
  have ht := h.self_of_nhds
  refine ⟨?_,?_⟩
  · filter_upwards [hs] with s hs i x hx
    exact ((hs.1 i x hx).sub (ht.1 i x hx)).div_const
  intro i j x hx ho y hy hm
  have ha : AnalyticAt ℂ (P.affineChange d (f t) i j) (x,t) := by
    have hj := ht.1 j _ (interior_subset (P.mem_interior i j _ ho))
    exact ((P.analytic_factor i j _ ho).mul (hj.comp (P.analytic_coord i j _ ho))).add (hd i j _ ho)
  have h₁ := hy.prodMk_nhds (tendsto_id.mono_right hl')
  have h₀ := hy.prodMk_nhds (tendsto_const_nhds (x := t))
  have hd' := (analyticAt_dslope_snd ha).continuousAt.tendsto.comp h₁
  rw [dslope_same] at hd'
  have hne : ∀ᶠ s in (l : Filter ℂ), s ≠ t := hl self_mem_nhdsWithin
  have huv := (P.isOpen_overlap i j).eventually_mem ho
  apply hd'.congr'
  filter_upwards [hs,hm,hne,h₁.eventually huv,h₀.eventually huv] with s hv hy' hn h1 h0
  change dslope (fun z ↦ P.affineChange d (f t) i j (y s,z)) t s = _
  rw [error_slopeAt_affine hv ht hy' h1 h0,dslope_of_ne _ hn,slope_def_module,smul_eq_mul,
    div_eq_inv_mul]

variable [Finite ι]

/-- The kernel hypothesis makes the derivative independent of the
ultrafilter used to take the limit. -/
theorem HasTrivialKernel.differentiableAt (hk : P.HasTrivialKernel t)
    (hc : P.Covers t) (hd : ∀ i j, AnalyticOnNhd ℂ (d i j) (P.overlap i j))
    (h : ∀ᶠ s in 𝓝 t, P.AffineSectionAt d s (f s))
    {i : ι} {x : F} (hx : x ∈ interior (P.K i)) :
    DifferentiableAt ℂ (fun z : F × ℂ ↦ f z.2 i z.1) (x,t) := by
  have hlim {L : Ultrafilter ℂ} (hl : (L : Filter ℂ) ≤ 𝓝[≠] t) :=
    hk.exists_limit (hl.trans nhdsWithin_le_nhds) hc (approximates_slopeAt_affine hl hd h)
  obtain ⟨g,hg,_⟩ := hlim (Ultrafilter.of_le (𝓝[≠] t))
  refine differentiableAt_of_parameter_slope (f := fun y s ↦ f s i y) (c := g i x)
    (h.self_of_nhds.1 i x (interior_subset hx)).differentiableAt ?_
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro L hL
  have h₁ := (tendsto_fst (f := 𝓝[≠] t) (g := 𝓝 x)).mono_left hL
  have h₂ := (tendsto_snd (f := 𝓝[≠] t) (g := 𝓝 x)).mono_left hL
  obtain ⟨u,hu,hu'⟩ := hlim (L := L.map Prod.fst) h₁
  rw [sub_eq_zero.mp (hk _ (hg.sub hu) i x hx)]
  have hf : Tendsto Prod.fst (L : Filter (ℂ × F)) (L.map Prod.fst : Ultrafilter ℂ) := le_rfl
  exact (hu' i x hx).comp (hf.prodMk h₂)

/-- No continuity of the chosen family in the parameter is assumed. -/
theorem analyticAt_of_affineSection (hd : ∀ i j, AnalyticOnNhd ℂ (d i j) (P.overlap i j))
    (h : ∀ᶠ s in 𝓝 t, P.Covers s ∧ P.HasTrivialKernel s ∧ P.AffineSectionAt d s (f s))
    {i : ι} {x : F} (hx : x ∈ interior (P.K i)) :
    AnalyticAt ℂ (fun z : F × ℂ ↦ f z.2 i z.1) (x,t) := by
  let g := fun z : F × ℂ ↦ f z.2 i z.1
  apply DifferentiableOn.analyticAt_of_finiteDimensional (s := {z | DifferentiableAt ℂ g z})
    (fun _ hz ↦ (show DifferentiableAt ℂ g _ from hz).differentiableWithinAt)
  rw [nhds_prod_eq]
  filter_upwards [(isOpen_interior.eventually_mem hx).prod_mk (eventually_eventually_nhds.mpr h)]
    with ⟨y,s⟩ hs
  obtain ⟨hc,hk,_⟩ := hs.2.self_of_nhds
  exact hk.differentiableAt hc hd (hs.2.mono fun _ hh ↦ hh.2.2) hs.1

end ComplexGeometry.ParametricCharts
