module

import ComplexGeometry.Topology.Period.Path.PeriodSquareTube
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Algebra.Lattice.Complex.CenteredPeriodSquare

/-!
# Generation by a continued pair of periods
-/

@[expose] public noncomputable section

open Function Filter Set Metric Module
open scoped Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] {b : B}
  {L : B → Submodule ℤ ℂ} {u v : B → ℂ}

theorem eventually_periodPair (hu : ContinuousAt u b) (hv : ContinuousAt v b)
    (hi : LinearIndependent ℝ ![u b,v b]) (he : L b = Submodule.span ℤ {u b,v b})
    (h₁ : ∀ᶠ c in 𝓝 b, u c ∈ L c) (h₂ : ∀ᶠ c in 𝓝 b, v c ∈ L c)
    (hm : ∀ t : ℂ, (t ∈ L b → t = 0) →
      ∀ᶠ z in 𝓝 (t,b), z.1 ∈ L z.2 → z.1 = 0) :
    ∀ᶠ c in 𝓝 b, LinearIndependent ℝ ![u c,v c] ∧ L c = Submodule.span ℤ {u c,v c} := by
  filter_upwards [h₁,h₂,eventually_independent_periods hu hv hi,
    eventually_small_periods hu hv hi he hm] with c huc hvc hic hc
  exact ⟨hic,eq_lattice_of_small_periods ⟨u c,v c,hic⟩ huc hvc hc⟩

end ComplexGeometry
