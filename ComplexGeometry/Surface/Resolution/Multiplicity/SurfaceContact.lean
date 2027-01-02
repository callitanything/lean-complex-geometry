module

import ComplexGeometry.Surface.Resolution.Multiplicity.PlaneMultiplicity
public import ComplexGeometry.Analysis.PlaneCurve.VerticalCenter
public import ComplexGeometry.Divisor.Equation.PlaneEquation
public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity
import ComplexGeometry.Divisor.Arc.PlaneArcOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Finite contact at a nonsmooth point of a divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {L : LineCocycle E X ι} {s : L.sections} {x : X} {m k : ℕ}

/-- A witness to finite contact for an equation centered in the
vertical direction of order `m+1`. The order `k` is measured on the
horizontal axis for a lower vertical derivative. -/
def HasContactOrderAt (s : L.sections) (x : X) (m k : ℕ) : Prop :=
  ∃ (φ : ℂ × ℂ → X) (F : ℂ × ℂ → ℂ) (j : ℕ), φ 0 = x ∧
    IsPlaneEquation s φ F 0 ∧ IsVerticallyCentered F m ∧ j < m ∧ verticalContact F j = k

variable (e : E ≃L[ℂ] ℂ × ℂ)

include e in
theorem exists_contactOrderAt (hn : ¬ HasSmoothSupportAt s x)
    (hm : L.multiplicityAt s x = ↑(m+1 : ℕ)) :
    ∃ k, HasContactOrderAt s x m k := by
  have ht : L.multiplicityAt s x ≠ ⊤ := by simp [hm]
  obtain ⟨φ,F,hx,hφ,hv⟩ := PointBlowup.exists_vertical_order_eq_multiplicity e x s ht
  obtain ⟨ψ,G,hψ,hg,hc⟩ := hφ.exists_centered (hv.trans hm)
  have hw := hψ.trans hx
  obtain ⟨j,hj,hk⟩ := hg.exists_contact_of_not_smooth hc (by rwa [hw])
  exact ⟨_,ψ,G,j,hw,hg,hc,hj,(ENat.natCast_toNat hk).symm⟩

omit [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] in
theorem HasContactOrderAt.pos (h : HasContactOrderAt s x m k) : 0 < m := by
  obtain ⟨_,_,j,_,_,_,hj,_⟩ := h
  exact Nat.zero_lt_of_lt hj

omit [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] in
theorem HasContactOrderAt.eventually_lt (h : HasContactOrderAt s x m k) :
    ∀ᶠ y in 𝓝[≠] x, L.multiplicityAt s y < ↑(m+1 : ℕ) := by
  obtain ⟨φ,F,j,rfl,hφ,hc,hj,hk⟩ := h
  have ht := hφ.chart.continuousAt_localInverse.tendsto
  rw [hφ.chart.localInverse_left_inv hφ.chart.localInverse_mem_target] at ht
  have hz := hc.eventually_verticalOrder_lt hj (by simp [hk])
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hφ.chart.localInverse_eventuallyEq_right,ht.eventually hφ.eventually,
    ht.eventually (eventually_nhdsWithin_iff.mp hz)] with y he hψ hh hn
  have hi : hφ.chart.localInverse y ≠ 0 := by
    intro hy
    apply hn
    exact he.symm.trans (congrArg φ hy)
  have hle := hψ.multiplicityAt_le
  rw [show φ (hφ.chart.localInverse y) = y from he] at hle
  exact hle.trans_lt (hh hi)

include e in
theorem eventually_multiplicityAt_le (s : L.sections) (x : X) :
    ∀ᶠ y in 𝓝 x, L.multiplicityAt s y ≤ L.multiplicityAt s x := by
  by_cases hn : L.multiplicityAt s x = ⊤
  · simp [hn]
  obtain ⟨φ,F,hx,hφ,hv⟩ := PointBlowup.exists_vertical_order_eq_multiplicity e x s hn
  have ht := hφ.chart.continuousAt_localInverse.tendsto
  rw [hφ.chart.localInverse_left_inv hφ.chart.localInverse_mem_target,hx] at ht
  have he := hφ.chart.localInverse_eventuallyEq_right
  rw [hx] at he
  have hh := eventually_verticalOrder_le hφ.analytic (hv.trans (ENat.natCast_toNat hn).symm)
  rw [ENat.natCast_toNat hn] at hh
  filter_upwards [he,ht.eventually hφ.eventually,ht.eventually hh] with y hy hy' hle
  have hv' := hy'.multiplicityAt_le
  rw [show φ (hφ.chart.localInverse y) = y from hy] at hv'
  exact hv'.trans hle

end LineCocycle

end ComplexGeometry
