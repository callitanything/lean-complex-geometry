module

public import ComplexGeometry.Analysis.Gluing.Charts.ParametricCharts
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import ComplexGeometry.Analysis.Gluing.Normal.NormalLimit

/-!
# Passing to the limit on overlapping charts

An ultrafilter fixes the limiting process on every chart at once.
The gluing equation also controls a moving evaluation on a boundary
as soon as a second chart reads it in the interior.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ComplexGeometry.ParametricCharts

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {P : ParametricCharts ι F}
  {t : ℂ} {l : Ultrafilter ℂ} {f : ℂ → ι → F → ℂ} {d : ι → ι → F → ℂ}

/-- Convergence on the interiors with a moving evaluation point. -/
def Converges (P : ParametricCharts ι F) (l : Ultrafilter ℂ)
    (f : ℂ → ι → F → ℂ) (g : ι → F → ℂ) : Prop :=
  ∀ i, ∀ x ∈ interior (P.K i), Tendsto (fun p : ℂ × F ↦ f p.1 i p.2)
    ((l : Filter ℂ) ×ˢ 𝓝 x) (𝓝 (g i x))

variable {g : ι → F → ℂ}

theorem Converges.eval (h : P.Converges l f g) {i : ι} {x : F}
    (hx : x ∈ interior (P.K i)) {y : ℂ → F} (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun s ↦ f s i (y s)) l (𝓝 (g i x)) :=
  (h i x hx).comp (tendsto_id.prodMk hy)

theorem Converges.point (h : P.Converges l f g) {i : ι} {x : F}
    (hx : x ∈ interior (P.K i)) :
    Tendsto (fun s ↦ f s i x) l (𝓝 (g i x)) :=
  h.eval hx tendsto_const_nhds

theorem Converges.overlap (h : P.Converges l f g) (hl : (l : Filter ℂ) ≤ 𝓝 t)
    {i j : ι} {x : F} (ho : (x, t) ∈ P.overlap i j)
    {y : ℂ → F} (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun s ↦ P.factor i j (y s, s) * f s j (P.coord i j (y s, s))) l
      (𝓝 (P.factor i j (x, t) * g j (P.coord i j (x, t)))) := by
  have ht : Tendsto (fun s ↦ (y s, s)) l (𝓝 (x, t)) :=
    hy.prodMk_nhds (tendsto_id.mono_right hl)
  exact ((P.analytic_factor i j _ ho).continuousAt.tendsto.comp ht).mul
    (h.eval (P.mem_interior i j _ ho)
      ((P.analytic_coord i j _ ho).continuousAt.tendsto.comp ht))

private theorem Approximates.solves (h : P.Approximates l t f d) (hl : (l : Filter ℂ) ≤ 𝓝 t)
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) (interior (P.K i)))
    (hc : P.Converges l f g) : P.Solves t d g := by
  refine ⟨hg, fun i j x hx ho ↦ ?_⟩
  have hd := h.2 i j x (interior_subset hx) ho (fun _ ↦ x) tendsto_const_nhds
    (Eventually.of_forall fun _ ↦ interior_subset hx)
  exact tendsto_nhds_unique ((hc.point hx).sub (hc.overlap hl ho tendsto_const_nhds)) hd

theorem Approximates.tendsto_zero_on_overlap
    (h : P.Approximates l t f 0) (hl : (l : Filter ℂ) ≤ 𝓝 t)
    (hc : P.Converges l f g) (hz : ∀ i, ∀ x ∈ interior (P.K i), g i x = 0)
    {i j : ι} {x : F} (hx : x ∈ P.K i) (ho : (x, t) ∈ P.overlap i j)
    {y : ℂ → F} (hy : Tendsto y l (𝓝 x)) (hm : ∀ᶠ s in (l : Filter ℂ), y s ∈ P.K i) :
    Tendsto (fun s ↦ f s i (y s)) l (𝓝 0) := by
  have he := h.2 i j x hx ho y hy hm
  have ha := hc.overlap hl ho hy
  have ht := he.add ha
  rw [hz _ _ (P.mem_interior i j _ ho), mul_zero, add_zero] at ht
  simpa only [error, sub_add_cancel, Pi.zero_apply] using ht

theorem Approximates.exists_limit [FiniteDimensional ℂ F]
    (h : P.Approximates l t f d) (hl : (l : Filter ℂ) ≤ 𝓝 t)
    {C : ℝ} (hb : ∀ᶠ s in (l : Filter ℂ), ∀ i, ∀ x ∈ P.K i, ‖f s i x‖ ≤ C) :
    ∃ g, P.Solves t d g ∧ P.Converges l f g := by
  have hi (i : ι) := exists_analytic_limit_of_bounded l (isOpen_interior (s := P.K i))
    (fun s ↦ f s i) (C := C) (by
      filter_upwards [h.1, hb] with s hs hsb
      exact ⟨fun x hx ↦ (hs i x (interior_subset hx)).differentiableAt.differentiableWithinAt,
        fun x hx ↦ hsb i x (interior_subset hx)⟩)
  choose g hg hconv using hi
  exact ⟨g, h.solves hl hg hconv, hconv⟩

end ComplexGeometry.ParametricCharts
