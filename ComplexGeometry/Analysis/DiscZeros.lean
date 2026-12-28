module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.DiscreteSubset

/-!
# The zeros in a disc whose boundary contains none
-/

@[expose] public noncomputable section

open Filter Set Metric
open scoped Topology

namespace ComplexGeometry

/-- A closed disc of analyticity with no zeros on the bounding circle.
There may be any number of multiple zeros inside. -/
structure IsWeierstrassDisc (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  analytic : AnalyticOnNhd ℂ f (closedBall c r)
  boundary : ∀ z ∈ sphere c r, f z ≠ 0

namespace IsWeierstrassDisc

variable {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (h : IsWeierstrassDisc f c r)

include h

theorem exists_ne_zero : ∃ z ∈ closedBall c r, f z ≠ 0 := by
  have he : c + (r : ℂ) ∈ sphere c r := by
    simp [abs_of_pos h.pos]
  exact ⟨_, sphere_subset_closedBall he, h.boundary _ he⟩

theorem finite : {z ∈ closedBall c r | f z = 0}.Finite := by
  obtain ⟨w, hw, hn⟩ := h.exists_ne_zero
  have hc := (convex_closedBall c r).isConnected ⟨w, hw⟩
  have hz := h.analytic.preimage_zero_mem_codiscreteWithin hn hw hc
  apply ((isCompact_closedBall c r).finite_sdiff_of_mem_codiscreteWithin hz).subset
  exact fun z h ↦ ⟨h.1, fun h' ↦ h' h.2⟩

/-- The distinct roots, including those of higher multiplicity. -/
def zeros : Finset ℂ := h.finite.toFinset

theorem mem_zeros {z : ℂ} : z ∈ h.zeros ↔ z ∈ closedBall c r ∧ f z = 0 :=
  Set.Finite.mem_toFinset _

theorem mem_ball_of_mem_zeros {z : ℂ} (hz : z ∈ h.zeros) : z ∈ ball c r := by
  obtain ⟨ha, hb⟩ := h.mem_zeros.mp hz
  exact lt_of_le_of_ne (mem_closedBall.mp ha) fun he ↦ h.boundary z (mem_sphere.mpr he) hb

theorem order_ne_top {z : ℂ} (hz : z ∈ closedBall c r) : analyticOrderAt f z ≠ ⊤ := by
  obtain ⟨w, hw, hn⟩ := h.exists_ne_zero
  intro he
  exact hn (h.analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_closedBall _ _).isPreconnected hz (analyticOrderAt_eq_top.mp he) hw)

theorem order_pos {z : ℂ} (hz : z ∈ h.zeros) : 0 < analyticOrderNatAt f z := by
  obtain ⟨ha, hb⟩ := h.mem_zeros.mp hz
  apply Nat.pos_of_ne_zero
  intro he
  have hs := Nat.cast_analyticOrderNatAt (h.order_ne_top ha)
  rw [he, Nat.cast_zero] at hs
  exact (h.analytic z ha).analyticOrderAt_ne_zero.mpr hb hs.symm

/-- Number of zeros counted with multiplicity. -/
def degree : ℕ := ∑ z ∈ h.zeros, analyticOrderNatAt f z

theorem card_le_degree : h.zeros.card ≤ h.degree := by
  have hh := Finset.sum_le_sum (s := h.zeros) (f := fun _ ↦ 1)
    (g := analyticOrderNatAt f) (fun _ hz ↦ h.order_pos hz)
  simpa [degree] using hh

end IsWeierstrassDisc

end ComplexGeometry
