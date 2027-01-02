module

import ComplexGeometry.Analysis.Gluing.Arc.ArcCompatibility
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Analytic.Constructions
public import ComplexGeometry.Analysis.Gluing.Arc.TaylorArc

/-!
# Holomorphic dependence of a nonlinear obstruction coefficient

The chosen multilinear Taylor expansions may depend arbitrarily on the
parameter. The actual coefficient is recovered by differentiation in the
arc variable, so its holomorphic dependence follows from joint regularity.
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal
open Filter

namespace ComplexGeometry.SeriesMajorant

variable {V W Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem analyticAt_jet {a : ℂ → ℕ → V} {n : ℕ} {p : ℂ × ℂ}
    (ha : ∀ k < n, AnalyticAt ℂ (fun w ↦ a w k) p.1) :
    AnalyticAt ℂ (fun w : ℂ × ℂ ↦ jet n (a w.1) w.2) p := by
  let t := fun k (w : ℂ × ℂ) ↦ w.2 ^ k • a w.1 k
  have h (k) (hk : k ∈ range n) : AnalyticAt ℂ (t k) p := by
    have hs : AnalyticAt ℂ Prod.snd p := analyticAt_snd
    have hf : AnalyticAt ℂ Prod.fst p := analyticAt_fst
    exact (hs.pow k).smul ((ha k (mem_range.mp hk)).comp hf)
  apply ((range n).analyticAt_sum h).congr
  exact Eventually.of_forall fun w ↦ Finset.sum_apply w _ _

theorem analyticAt_derivative [CompleteSpace W] {f : ℂ × ℂ → W} {p : ℂ × ℂ}
    (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (fun w : ℂ × ℂ ↦ deriv (fun t ↦ f (w.1,t)) w.2) p := by
  let L := ContinuousLinearMap.apply ℂ W ((0 : ℂ), (1 : ℂ))
  apply ((L.analyticAt _).comp hf.fderiv).congr
  filter_upwards [hf.eventually_analyticAt] with w hw
  have hd : HasDerivAt (fun t : ℂ ↦ (w.1,t)) ((0 : ℂ), (1 : ℂ)) w.2 :=
    HasDerivAt.prodMk (hasDerivAt_const w.2 w.1) (hasDerivAt_id' w.2)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun t : ℂ ↦ (w.1,t)) w.2
    hw.differentiableAt.hasFDerivAt hd).deriv.symm

theorem analyticAt_iterated [CompleteSpace W] {f : ℂ × ℂ → W} {p : ℂ × ℂ}
    (hf : AnalyticAt ℂ f p) (n : ℕ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ ↦ iteratedDeriv n (fun t ↦ f (w.1,t)) w.2) p := by
  induction n with
  | zero => simpa
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact analyticAt_derivative ih

theorem analyticAt_remainder [CompleteSpace V] [CompleteSpace W]
    {a : ℂ → ℕ → V} {g : ℂ → V → W} {q : ℂ → FormalMultilinearSeries ℂ V W}
    {z : ℂ} {n : ℕ} (hn : 0 < n)
    (ha : ∀ k < n, AnalyticAt ℂ (fun w ↦ a w k) z) (h0 : ∀ᶠ w in 𝓝 z, a w 0 = 0)
    (hg : AnalyticAt ℂ (uncurry g) (z,0))
    (hq : ∀ᶠ w in 𝓝 z, HasFPowerSeriesAt (g w) (q w) 0) :
    AnalyticAt ℂ (fun w ↦ remainder (q w) (a w) n) z := by
  have hf : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (p.1,jet n (a p.1) p.2)) (z,0) :=
    analyticAt_fst.prod (analyticAt_jet ha)
  have hp : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ g p.1 (jet n (a p.1) p.2)) (z,0) :=
    hg.comp_of_eq hf (Prod.ext rfl (jet_zero h0.self_of_nhds n))
  have he : AnalyticAt ℂ (fun w : ℂ ↦ (w,(0 : ℂ))) z :=
    analyticAt_id.prod analyticAt_const
  have hcomp := (analyticAt_iterated hp n).comp_of_eq he rfl
  have hc : AnalyticAt ℂ (fun _ : ℂ ↦ (n.factorial : ℂ)⁻¹) z := analyticAt_const
  apply (hc.smul hcomp).congr
  filter_upwards [hq,h0] with w hw h0w
  exact (remainder_eq_jet hw h0w hn).symm

end ComplexGeometry.SeriesMajorant
