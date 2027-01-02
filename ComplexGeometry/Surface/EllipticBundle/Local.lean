module

import ComplexGeometry.Surface.EllipticBundle.Period.ContinuousSlope
import ComplexGeometry.Torus.EllipticCurve.Lift
public import ComplexGeometry.Manifold.FiberBundle.BundleChart
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import Mathlib.Topology.Homotopy.Lifting

/-!
# Comparing lifted fiber coordinates with local bundle charts

In a continuous family of holomorphic fiber coordinates the change
to a given bundle chart has locally constant linear part. Only its
translation term may fail to be holomorphic in the base variable.
-/

public section

open Function Filter Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.EllipticCoordinates

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F]
  {f : Y → EllipticQuotient B} (t : EllipticCoordinates E B F f)
  {U : Set (EllipticQuotient B)} (c : HolomorphicBundleChart E ℂ ℂ (EllipticQuotient F) f U)
  [IsZLattice ℝ F]

theorem affine_chart {z : ℂ} (hz : translationProjection B z ∈ U) {a : ℂ}
    (ha : translationProjection F a = (c.chart (t.proj (z, 0))).2) :
    ∃ k : rootsOfUnity 12 ℂ, ∀ w, (c.chart (t.proj (z, w))).2 =
      translationProjection F ((k.val : ℂ) * w + a) := by
  obtain ⟨α, hα⟩ := (t.hol z).exists_change (c.coordinate hz)
  have hr (w : ℂ) : (c.chart (t.proj (z, w))).2 = α (translationProjection F w) := by
    change (c.chart (t.coord z _)).2 = _
    rw [hα, comp_apply]
    exact congrArg Prod.snd (c.chart.right_inv (c.mem_target hz _))
  have hp := isCoveringMap_translationProjection F
  obtain ⟨v, ⟨hv, he⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    ⟨α ∘ translationProjection F, α.contMDiff.continuous.comp hp.continuous⟩
    0 a (ha.trans (hr 0))
  obtain ⟨k, hk, _, hn⟩ := affine_of_elliptic_lift F α v.continuous (congrFun he)
  have hpow : k ^ 12 = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rcases hn with h|h|h|h|h <;> rw [h] <;> decide
  refine ⟨rootsOfUnity.mkOfPowEq k hpow, fun w ↦ ?_⟩
  have h : translationProjection F (v w) = α (translationProjection F w) := congrFun he w
  rw [hr, ← h, hk, hv, rootsOfUnity.coe_mkOfPowEq]

variable [T2Space Y]

theorem eventually_chart {z : ℂ} (hz : translationProjection B z ∈ U) :
    ∃ (k : ℂˣ) (a : ℂ → ℂ), ∀ᶠ u in 𝓝 z, translationProjection B u ∈ U ∧
      ContinuousAt a u ∧ ∀ w, t.proj (u, w) =
        c.coord (translationProjection B u) (translationProjection F ((k : ℂ) * w + a u)) := by
  let r := fun u w ↦ (c.chart (t.proj (u, w))).2
  have hu : ∀ᶠ u in 𝓝 z, translationProjection B u ∈ U :=
    (isCoveringMap_translationProjection B).continuous.continuousAt (c.isOpen.mem_nhds hz)
  have hr (u : ℂ) (h : translationProjection B u ∈ U) (w : ℂ) :
      ContinuousAt (fun v ↦ r v w) u := by
    have hy := c.mem_source (y := t.proj (u, w)) (by rw [t.base]; exact h)
    have hc := (c.chart.contMDiffOn_toFun.contMDiffAt (c.chart.open_source.mem_nhds hy)).continuousAt
    have hcut : ContinuousAt (fun v : ℂ ↦ t.proj (v, w)) u :=
      (t.quotient.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    exact (hc.comp_of_eq hcut rfl).snd
  obtain ⟨b, hb⟩ := (show Surjective (translationProjection F) from Quotient.mk_surjective) (r z 0)
  have hi := isLocalDiffeomorph_translationProjection F b
  let a := fun u ↦ hi.localInverse (r u 0)
  have hin : ∀ᶠ u in 𝓝 z, r u 0 ∈ hi.localInverse.source := by
    apply (hr z hz 0).preimage_mem_nhds
    rw [← hb]
    exact hi.localInverse_open_source.mem_nhds hi.localInverse_mem_source
  have ha : ∀ᶠ u in 𝓝 z, ContinuousAt a u := by
    filter_upwards [hu, hin] with u h h'
    exact ((hi.localInverse.contMDiffOn_toFun.contMDiffAt
      (hi.localInverse_open_source.mem_nhds h')).continuousAt).comp_of_eq (hr u h 0) rfl
  obtain ⟨k, hk⟩ := eventually_elliptic_slope F (f := r) (n := 12)
    (hr z hz) ha.self_of_nhds (by
      filter_upwards [hu, hin] with u h h'
      exact t.affine_chart c h (hi.localInverse_right_inv h'))
  refine ⟨k.val, a, ?_⟩
  filter_upwards [hu, ha, hk] with u h hc he
  refine ⟨h, hc, fun w ↦ ?_⟩
  have hy := c.mem_source (y := t.proj (u, w)) (by rw [t.base]; exact h)
  unfold r at he
  rw [HolomorphicBundleChart.coord, ← he w, ← show f (t.proj (u, w)) = _ from t.base _,
    ← c.fst _ hy, Prod.mk.eta]
  exact (c.chart.left_inv hy).symm

end ComplexGeometry.EllipticCoordinates
