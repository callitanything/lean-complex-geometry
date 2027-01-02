module

import ComplexGeometry.Analysis.Gluing.Charts.ChartEstimate
public import ComplexGeometry.Analysis.Gluing.Charts.ChartLimit
import ComplexGeometry.Analysis.Gluing.Charts.ChartEquations
import Mathlib.Tactic.Positivity.Finset

/-!
# Limits of inhomogeneous gluing equations with trivial kernel

The compactness argument applies to the solutions themselves and to
their difference quotients. For the former, values in a prescribed
closed set persist in the limiting solution.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ComplexGeometry.ParametricCharts

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (P : ParametricCharts ι F)

/-- Only the zero homogeneous solution is defined on the interiors. -/
def HasTrivialKernel (t : ℂ) : Prop :=
  ∀ g, P.Solves t 0 g → ∀ i, ∀ x ∈ interior (P.K i), g i x = 0

/-- The inhomogeneous terms are read on overlaps at the current parameter. -/
def AffineSectionAt (d : ι → ι → F × ℂ → ℂ) (t : ℂ) (g : ι → F → ℂ) : Prop :=
  (∀ i, AnalyticOnNhd ℂ (g i) (P.K i)) ∧
  ∀ i j, ∀ x ∈ P.K i, (x,t) ∈ P.overlap i j → P.error t g i j x = d i j (x,t)

variable {P} {t : ℂ} {l : Ultrafilter ℂ} {f : ℂ → ι → F → ℂ}
  {d : ι → ι → F × ℂ → ℂ} {b : ι → ι → F → ℂ}

theorem approximates_affine (hl : (l : Filter ℂ) ≤ 𝓝 t)
    (hd : ∀ i j, ContinuousOn (d i j) (P.overlap i j))
    (hf : ∀ᶠ s in (l : Filter ℂ), P.AffineSectionAt d s (f s)) :
    P.Approximates l t f (fun i j x ↦ d i j (x,t)) := by
  refine ⟨hf.mono (fun _ hs ↦ hs.1),?_⟩
  intro i j x hx ho y hy hm
  have hz := hy.prodMk_nhds (tendsto_id.mono_right hl)
  apply (((hd i j).continuousAt ((P.isOpen_overlap i j).mem_nhds ho)).tendsto.comp hz).congr'
  filter_upwards [hf,hm,hz.eventually ((P.isOpen_overlap i j).eventually_mem ho)] with s hs hy' he
  exact (hs.2 i j _ hy' he).symm

variable [Finite ι] [FiniteDimensional ℂ F]

theorem HasTrivialKernel.exists_limit (hk : P.HasTrivialKernel t)
    (hl : (l : Filter ℂ) ≤ 𝓝 t) (hcov : P.Covers t) (h : P.Approximates l t f b) :
    ∃ g, P.Solves t b g ∧ P.Converges l f g := by
  by_cases hb : ∃ C : ℝ, ∀ᶠ s in (l : Filter ℂ), P.BoundedBy (f s) C
  · obtain ⟨C,hC⟩ := hb
    exact h.exists_limit hl (C := C) hC
  obtain ⟨c,hc,hn⟩ := P.exists_normalized_of_unbounded
    (h.1.mono fun _ hs i ↦ (hs i).continuousOn) hb
  have hu := h.mul_zero hc
  obtain ⟨g,hg,hg'⟩ := hu.exists_limit hl (C := 1) (hn.mono fun _ hs ↦ hs.1)
  exact (not_normalized_of_zero_limit hu hl hcov hg' (hk g hg) hn).elim

theorem HasTrivialKernel.exists_solution_of_frequently (hk : P.HasTrivialKernel t)
    (hcov : P.Covers t) (hd : ∀ i j, ContinuousOn (d i j) (P.overlap i j))
    {S : Set ℂ} (hS : IsClosed S)
    (h : ∃ᶠ s in 𝓝 t, ∃ u, P.AffineSectionAt d s u ∧ ∀ i, ∀ x ∈ P.K i, u i x ∈ S) :
    ∃ g, P.Solves t (fun i j x ↦ d i j (x,t)) g ∧
      ∀ i, ∀ x ∈ interior (P.K i), g i x ∈ S := by
  let V := {s | ∃ u, P.AffineSectionAt d s u ∧ ∀ i, ∀ x ∈ P.K i, u i x ∈ S}
  have hne : (𝓝 t ⊓ 𝓟 V).NeBot := frequently_iff_neBot.mp h
  let L := Ultrafilter.of (𝓝 t ⊓ 𝓟 V)
  have hl : (L : Filter ℂ) ≤ 𝓝 t := (Ultrafilter.of_le _).trans inf_le_left
  have hm : ∀ᶠ s in (L : Filter ℂ), s ∈ V :=
    le_principal_iff.mp ((Ultrafilter.of_le _).trans inf_le_right)
  choose! f hf hf' using (show ∀ s ∈ V, ∃ u, P.AffineSectionAt d s u ∧
    ∀ i, ∀ x ∈ P.K i, u i x ∈ S from fun _ h' ↦ h')
  have ha : ∀ᶠ s in (L : Filter ℂ), P.AffineSectionAt d s (f s) :=
    hm.mono fun s hs ↦ hf s hs
  obtain ⟨g,hg,hg'⟩ := hk.exists_limit hl hcov (approximates_affine hl hd ha)
  refine ⟨g,hg,fun i x hx ↦ ?_⟩
  exact hS.mem_of_tendsto (hg'.point hx) (hm.mono fun s hs ↦ hf' s hs i x (interior_subset hx))

end ComplexGeometry.ParametricCharts
