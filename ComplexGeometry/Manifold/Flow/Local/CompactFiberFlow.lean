module

import ComplexGeometry.Manifold.Flow.Local.LocalFiberFlow
public import Mathlib.Topology.Maps.Proper.Basic
public import ComplexGeometry.Manifold.Flow.Local.FiberFlowAt

/-!
# A common time disc for local solutions near a compact fiber
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B : Type*} {p : X → B} {V : X → E} {F G : ℂ → X → X} {x : X} {t : ℂ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace B] [ChartedSpace D B]

theorem HasFiberTimeCoordinate.exists_flow_disc
    (hp : Continuous p) (h : HasFiberTimeCoordinate D p V x) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → X → X, ∀ᶠ y in 𝓝 x, ∀ t ∈ ball (0 : ℂ) r,
      IsFiberFlowAt p V F t y := by
  obtain ⟨F,hF⟩ := h.exists_local_flow hp
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp hF
  obtain ⟨r,hr,hUr⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r,hr,F,?_⟩
  filter_upwards [hW] with y hy
  exact fun t ht ↦ hUW (show (t,y) ∈ U ×ˢ W from ⟨hUr ht,hy⟩)

theorem exists_flow_disc_of_isCompact {K : Set X} (hK : IsCompact K) (hp : Continuous p)
    (h : ∀ x ∈ K, HasFiberTimeCoordinate D p V x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∃ F : ℂ → X → X, ∀ᶠ y in 𝓝 x, ∀ t ∈ ball (0 : ℂ) r,
      IsFiberFlowAt p V F t y := by
  let P (r : ℝ) (x : X) := ∃ F : ℂ → X → X, ∀ᶠ y in 𝓝 x, ∀ t ∈ ball (0 : ℂ) r,
    IsFiberFlowAt p V F t y
  have hm {r R : ℝ} {x : X} (he : r ≤ R) (hh : P R x) : P r x := by
    obtain ⟨F,hF⟩ := hh
    exact ⟨F,hF.mono fun _ hy t ht ↦ hy t (ball_subset_ball he ht)⟩
  refine hK.induction_on (p := fun A ↦ ∃ r, 0 < r ∧ ∀ x ∈ A, P r x) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,fun _ hx ↦ False.elim hx⟩
  · rintro A B hAB ⟨r,hr,ht⟩
    exact ⟨r,hr,fun x hx ↦ ht x (hAB hx)⟩
  · rintro A B ⟨r,hr,ha⟩ ⟨s,hs,hb⟩
    exact ⟨min r s,lt_min hr hs,fun x hx ↦ hx.elim
      (fun g ↦ hm (min_le_left _ _) (ha x g)) (fun g ↦ hm (min_le_right _ _) (hb x g))⟩
  · intro a ha
    obtain ⟨r,hr,F,hF⟩ := (h a ha).exists_flow_disc hp
    exact ⟨{x | P r x},mem_nhdsWithin_of_mem_nhds
      (hF.eventually_nhds.mono fun _ hh ↦ ⟨F,hh⟩),r,hr,fun _ hx ↦ hx⟩

theorem exists_flow_disc_of_proper (hp : IsProperMap p) {b : B}
    (h : ∀ x, p x = b → HasFiberTimeCoordinate D p V x) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ c in 𝓝 b, ∀ x, p x = c →
      ∃ F : ℂ → X → X, ∀ᶠ y in 𝓝 x, ∀ t ∈ ball (0 : ℂ) r, IsFiberFlowAt p V F t y := by
  obtain ⟨r,hr,ht⟩ := exists_flow_disc_of_isCompact
    (hp.isCompact_preimage (isCompact_singleton (x := b))) hp.continuous h
  refine ⟨r,hr,hp.isClosedMap.eventually_nhds_fiber b ?_⟩
  intro a ha
  obtain ⟨F,hF⟩ := ht a ha
  exact hF.eventually_nhds.mono fun _ hh ↦ ⟨F,hh⟩

end ComplexGeometry
