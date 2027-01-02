module

import ComplexGeometry.Analysis.Hypersurface.Branches.AnalyticRoots
public import ComplexGeometry.Analysis.Hypersurface.Branches.GenericRoots
import ComplexGeometry.Analysis.Disc.Root.DiscStability

/-!
# Approximating the selected graph over generic parameters

A holomorphic function with a nonzero germ has dense nonvanishing
locus on a small ball. Persistence carries this density to the roots
that avoid the second equation.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F G : E × ℂ → ℂ} {a : E} {z c : ℂ} {r : ℝ}

theorem eventually_frequently_ne_zero_of_analyticAt {D : E → ℂ} (ha : AnalyticAt ℂ D a)
    (hn : ∃ᶠ b in 𝓝 a, D b ≠ 0) :
    ∀ᶠ b in 𝓝 a, ∃ᶠ y in 𝓝 b, D y ≠ 0 := by
  obtain ⟨r, hr, hD⟩ := ha.exists_ball_analyticOnNhd
  obtain ⟨w, hwn, hw⟩ := (hn.and_eventually (ball_mem_nhds a hr)).exists
  filter_upwards [ball_mem_nhds a hr] with b hb
  by_contra hnot
  have hz : ∀ᶠ y in 𝓝 b, D y = 0 := by
    simpa only [not_frequently, not_not] using hnot
  have he : D =ᶠ[𝓝 b] (fun _ ↦ 0) := hz
  have hh := hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball a r).isPreconnected
    hb he hw
  exact hwn hh

namespace IsWeierstrassDisc

variable [FiniteDimensional ℂ E] (h : IsWeierstrassDisc (fun z ↦ F (a, z)) c r)
  (hF : ∀ z ∈ closedBall c r, AnalyticAt ℂ F (a, z))
  (hG : ∀ z ∈ closedBall c r, AnalyticAt ℂ G (a, z))

include h hF hG

theorem closure_generic_discRoots {D : E → ℂ} (ha : AnalyticAt ℂ D a)
    (hn : ∃ᶠ b in 𝓝 a, D b ≠ 0) :
    ∀ᶠ p : E × ℂ in 𝓝 (a, c), F p = 0 → G p ≠ 0 →
      p ∈ closure {q : E × ℂ | D q.1 ≠ 0 ∧ q.2 ∈ discRoots F G c r q.1} := by
  have hFnear : ∀ᶠ b in 𝓝 a, ∀ z ∈ closedBall c r, AnalyticAt ℂ F (b,z) :=
    (isCompact_closedBall c r).eventually_forall_of_forall_eventually
      (fun z hz ↦ (hF z hz).eventually_analyticAt)
  have hGnear : ∀ᶠ b in 𝓝 a, ∀ z ∈ closedBall c r, AnalyticAt ℂ G (b,z) :=
    (isCompact_closedBall c r).eventually_forall_of_forall_eventually
      (fun z hz ↦ (hG z hz).eventually_analyticAt)
  have hbase := (h.eventually (fun _ ↦ rfl) hF).and
    (hFnear.and (hGnear.and (eventually_frequently_ne_zero_of_analyticAt ha hn)))
  have hprod : ∀ᶠ p : E × ℂ in 𝓝 (a,c),
      (∃ hd : IsWeierstrassDisc (fun z ↦ F (p.1,z)) c r,
        (∀ z ∈ closedBall c r, AnalyticAt ℂ F (p.1,z)) ∧
        (∀ z ∈ closedBall c r, AnalyticAt ℂ G (p.1,z)) ∧
        (∃ᶠ b in 𝓝 p.1, D b ≠ 0)) ∧ p.2 ∈ ball c r := by
    simpa only [nhds_prod_eq, exists_prop, mem_ball] using hbase.prod_mk (ball_mem_nhds c h.pos)
  filter_upwards [hprod] with p hp hpzero hpG
  obtain ⟨hdisc, hFa, hGa, hfreq⟩ := hp.1
  have hz : p.2 ∈ discRoots F G c r p.1 :=
    hdisc.mem_discRoots.mpr ⟨hp.2, hpzero, hpG⟩
  apply mem_closure_iff_nhds.mpr
  intro V hV
  have hpers := hdisc.persistent_discRoots hFa hGa hz hV
  obtain ⟨b, hbD, w, hw, hwV⟩ := (hfreq.and_eventually hpers).exists
  exact ⟨(b,w), hwV, hbD, hw⟩

end IsWeierstrassDisc

end ComplexGeometry
