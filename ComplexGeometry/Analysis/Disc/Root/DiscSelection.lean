module

import ComplexGeometry.Analysis.Disc.Root.DiscStability
public import ComplexGeometry.Analysis.Disc.Trace.DiscMoments
import ComplexGeometry.Topology.Map.Finite.FiniteSelection
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Continuous choice of roots and preservation of vanishing conditions
-/

public section

open Set Filter Metric
open scoped Topology

namespace ComplexGeometry.IsWeierstrassDisc

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace A] {p : A → E} {F : E × ℂ → ℂ} {c : ℂ} {r : ℝ}
  (H : ∀ a, IsWeierstrassDisc (fun z ↦ F (p a, z)) c r)
  (hp : Continuous p) (hF : ∀ a, ∀ z ∈ closedBall c r, AnalyticAt ℂ F (p a, z))

include hp hF

theorem persistent (a : A) (z : ℂ) (hz : z ∈ (H a).zeros) (V : Set ℂ) (hv : V ∈ 𝓝 z) :
    ∀ᶠ b in 𝓝 a, ∃ w ∈ (H b).zeros, w ∈ V := by
  obtain ⟨hs, he⟩ := (H a).mem_zeros.mp hz
  have hi : ∀ᶠ w in 𝓝[≠] z, F (p a, w) ≠ 0 :=
    ((H a).analytic z hs).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h ↦ (H a).order_ne_top hs (analyticOrderAt_eq_top.mpr h))
  have ht : Set.univ ×ˢ (closedBall c r ∩ V) ∈ 𝓝 (p a,z) :=
    prod_mem_nhds univ_mem (inter_mem (closedBall_mem_nhds_of_mem
      ((H a).mem_ball_of_mem_zeros hz)) hv)
  have h := eventually_exists_zero_snd (hF a z hs) he hi ht
  filter_upwards [(hp.tendsto a).eventually h] with b hb
  obtain ⟨w, hw, hw'⟩ := hb
  exact ⟨w, (H b).mem_zeros.mpr ⟨hw.2.1, hw'⟩, hw.2.2⟩

variable [T2Space A]

theorem exists_continuous_zero [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {a : A} {z : ℂ} (hz : z ∈ (H a).zeros)
    (hc : ∀ b, (H b).zeros.card = (H a).zeros.card) :
    ∃ g : C(A, ℂ), g a = z ∧ ∀ b, g b ∈ (H b).zeros :=
  FiniteSelection.exists_continuous (persistent H hp hF) hz hc

/-- Constancy of a test count makes vanishing invariant along any
continuous branch, regardless of multiplicity. -/
theorem zero_iff [PreconnectedSpace A] {g : C(A, ℂ)} (hg : ∀ b, g b ∈ (H b).zeros)
    {G : E × ℂ → ℂ} (hG : ∀ a, ∀ z ∈ closedBall c r, ContinuousAt G (p a, z))
    {d : ℕ} (hc : ∀ a, (H a).countNonzero (fun z ↦ G (p a,z)) = d) (a b : A) :
    G (p a, g a) = 0 ↔ G (p b, g b) = 0 := by
  let U : Set (A × ℂ) := {q | G (p q.1, q.2) ≠ 0}
  let : ∀ q, Decidable (q ∈ U) := fun q ↦ inferInstanceAs (Decidable (G (p q.1, q.2) ≠ 0))
  have hu : ∀ x, ∀ z ∈ (H x).zeros, (x,z) ∈ U → U ∈ 𝓝 (x,z) := by
    intro x z hz hn
    have ht := (hG x z ((H x).mem_zeros.mp hz).1).comp_of_eq
      (show ContinuousAt (fun q : A × ℂ ↦ (p q.1, q.2)) (x,z) from
        ((hp.comp continuous_fst).prodMk continuous_snd).continuousAt) rfl
    exact ht.eventually_ne hn
  exact not_iff_not.mp (FiniteSelection.test_iff (U := U) (g := g) (d := d)
    (persistent H hp hF) hg hu hc a b)

end ComplexGeometry.IsWeierstrassDisc
