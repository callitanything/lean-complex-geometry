module

public import ComplexGeometry.Analysis.Preparation.DiscDivision
import ComplexGeometry.Analysis.Disc.Root.DiscStability
import ComplexGeometry.Analysis.Preparation.WeierstrassPreparation

/-!
# Weierstrass division on a product neighborhood and for germs
-/

public section

open Filter Metric Polynomial Set
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F G : E × ℂ → ℂ} {a : E} {c : ℂ} {r : ℝ}

/-- One fixed contour computes the division on a product neighborhood.
There is no restriction on the number of distinct zeros in any slice. -/
theorem IsWeierstrassDisc.eventually_discDivision
    (hd : IsWeierstrassDisc (fun z ↦ F (a,z)) c r)
    (ha : ∀ z ∈ closedBall c r, AnalyticAt ℂ F (a,z))
    (hb : ∀ z ∈ closedBall c r, AnalyticAt ℂ G (a,z)) :
    ∀ᶠ x in 𝓝 a, ∀ z ∈ ball c r,
      AnalyticAt ℂ (fun p : E × ℂ ↦ discQuotient (fun w ↦ F (p.1,w))
        (fun w ↦ G (p.1,w)) c r p.2) (x,z) ∧
      G (x,z) = discQuotient (fun w ↦ F (x,w)) (fun w ↦ G (x,w)) c r z * F (x,z) +
        (discRemainder (fun w ↦ F (x,w)) (fun w ↦ G (x,w)) c r hd.degree).eval z := by
  have hA : ∀ᶠ x in 𝓝 a, ∀ z ∈ closedBall c r, AnalyticAt ℂ F (x,z) :=
    (isCompact_closedBall c r).eventually_forall_of_forall_eventually
      fun z hz ↦ (ha z hz).eventually_analyticAt
  have hB : ∀ᶠ x in 𝓝 a, ∀ z ∈ closedBall c r, AnalyticAt ℂ G (x,z) :=
    (isCompact_closedBall c r).eventually_forall_of_forall_eventually
      fun z hz ↦ (hb z hz).eventually_analyticAt
  filter_upwards [hd.eventually_degree_eq ha, hA, hB] with x hx ha' hb' z hz
  obtain ⟨h,he⟩ := hx
  refine ⟨h.analyticAt_discQuotient ha' (fun w hw ↦ hb' w (sphere_subset_closedBall hw)) hz,?_⟩
  have hg : AnalyticOnNhd ℂ (fun w ↦ G (x,w)) (closedBall c r) :=
    fun w hw ↦ (hb' w hw).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  rw [← he]
  exact h.discDivision hg hz

/-- **Weierstrass division** by any germ with nonzero vertical restriction.
The degree of the remainder is strictly below the order of the restriction.
For uniqueness use `weierstrass_division_unique`. -/
theorem weierstrass_division (hF : AnalyticAt ℂ F (a,c))
    (hn : analyticOrderAt (fun z ↦ F (a,z)) c ≠ ⊤) (hG : AnalyticAt ℂ G (a,c)) :
    ∃ (Q : E × ℂ → ℂ) (R : E → ℂ[X]), AnalyticAt ℂ Q (a,c) ∧
      IsWeierstrassRemainderAt R a (analyticOrderNatAt (fun z ↦ F (a,z)) c) ∧
      ∀ᶠ p in 𝓝 (a,c), G p = Q p * F p + (R p.1).eval p.2 := by
  obtain ⟨r,h,ha,hi,hY⟩ := exists_weierstrassDisc hF hn hG.eventually_analyticAt
  have hb := hY.self_of_nhds
  have hs := h.eventually_discDivision ha hb
  rw [← h.degree_eq_order hi]
  refine ⟨_, _, (hs.self_of_nhds c (mem_ball_self h.pos)).1,
    h.isWeierstrassRemainderAt_discRemainder ha
      (fun w hw ↦ hb w (sphere_subset_closedBall hw)), ?_⟩
  filter_upwards [prod_mem_nhds hs (ball_mem_nhds _ h.pos)] with p hp
  exact (hp.1 _ hp.2).2

end ComplexGeometry
