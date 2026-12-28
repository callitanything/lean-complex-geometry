module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Finite levels of a nonconstant analytic function on a compact connected set
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace ComplexGeometry

theorem finite_analytic_level {K : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K)
    (hc : IsPreconnected K) (hf : AnalyticOnNhd ℂ f K)
    {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) (hne : f a ≠ f b) (y : ℂ) :
    {z ∈ K | f z = y}.Finite := by
  by_contra hinf
  obtain ⟨x,hx,he⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK
    (fun _ h ↦ h.1)
  have hh : EqOn f (fun _ ↦ y) K :=
    hf.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hc hx
      ((accPt_iff_frequently_nhdsNE.mp he).mono fun _ h ↦ h.2)
  exact hne ((hh ha).trans (hh hb).symm)

end ComplexGeometry
