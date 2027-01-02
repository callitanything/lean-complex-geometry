module

import ComplexGeometry.Analysis.Preparation.DiscPreparation
public import ComplexGeometry.Analysis.Disc.Trace.DiscNewton
public import ComplexGeometry.Analysis.Preparation.AnalyticCoefficients
import ComplexGeometry.Analysis.Disc.Root.DiscStability

/-!
# Weierstrass preparation for germs in finite-dimensional complex spaces
-/

public section

open Filter Metric Polynomial Set
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : E × ℂ → ℂ} {a : E} {c : ℂ}

/-- The central disc can be chosen inside any prescribed neighborhood
together with all nearby parallel discs. -/
theorem exists_weierstrassDisc (hF : AnalyticAt ℂ F (a,c))
    (hn : analyticOrderAt (fun z ↦ F (a,z)) c ≠ ⊤) {Y : E × ℂ → Prop}
    (hY : ∀ᶠ p in 𝓝 (a,c), Y p) :
    ∃ r : ℝ, ∃ h : IsWeierstrassDisc (fun z ↦ F (a,z)) c r,
      (∀ z ∈ closedBall c r, AnalyticAt ℂ F (a,z)) ∧
      (∀ z ∈ h.zeros, z = c) ∧ (∀ᶠ x in 𝓝 a, ∀ z ∈ closedBall c r, Y (x,z)) := by
  have hf : AnalyticAt ℂ (fun z ↦ F (a,z)) c :=
    hF.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hi := hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (mt analyticOrderAt_eq_top.mpr hn)
  have he : ∀ᶠ p in 𝓝 (a,c), Y p ∧ AnalyticAt ℂ F p ∧ (p.2 ≠ c → F (a,p.2) ≠ 0) :=
    hY.and (hF.eventually_analyticAt.and
      ((show Tendsto Prod.snd (𝓝 (a,c)) (𝓝 c) from continuousAt_snd).eventually
        (p := fun z ↦ z ≠ c → F (a,z) ≠ 0) (eventually_nhdsWithin_iff.mp hi)))
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp he
  rw [← closedBall_prod_same] at hsub
  have ha := mem_closedBall_self (x := a) hr.le
  have hA (z) (hz : z ∈ closedBall c r) : AnalyticAt ℂ F (a,z) := (hsub ⟨ha,hz⟩).2.1
  have hu (z) (hz : z ∈ closedBall c r) (he : F (a,z) = 0) : z = c :=
    of_not_not fun hn ↦ (hsub (show (a,z) ∈ closedBall a r ×ˢ closedBall c r from
      ⟨ha,hz⟩)).2.2 hn he
  have h : IsWeierstrassDisc (fun z ↦ F (a,z)) c r := by
    refine ⟨hr, fun z hz ↦ (hA z hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
      fun z hz he ↦ ?_⟩
    exact sphere_disjoint_ball.ne_of_mem hz (mem_ball_self hr)
      (hu z (sphere_subset_closedBall hz) he)
  refine ⟨r,h,hA,fun z hz ↦ hu z (h.mem_zeros.mp hz).1 (h.mem_zeros.mp hz).2,?_⟩
  filter_upwards [closedBall_mem_nhds _ hr] with x hx z hz
  exact (hsub ⟨hx,hz⟩).1

variable [FiniteDimensional ℂ E]

theorem IsWeierstrassDisc.isWeierstrassPolynomialAt {r : ℝ}
    (h : IsWeierstrassDisc (fun z ↦ F (a,z)) c r)
    (ha : ∀ z ∈ closedBall c r, AnalyticAt ℂ F (a,z)) (hi : ∀ z ∈ h.zeros, z = c) :
    IsWeierstrassPolynomialAt (fun x ↦ discPolynomial (fun z ↦ F (x,z)) c r)
      a c (analyticOrderNatAt (fun z ↦ F (a,z)) c) := by
  rw [← h.degree_eq_order hi]
  exact ⟨h.analyticAt_coeff_discPolynomial ha, h.discPolynomial_eq.trans (h.polynomial_eq_pow hi),
    h.eventually_monic_discPolynomial ha⟩

/-- **Weierstrass preparation**. A nonzero vertical germ determines the
degree of a monic polynomial and the central specialization. The other
factor is jointly analytic and invertible at the marked point. -/
theorem weierstrass_preparation (hF : AnalyticAt ℂ F (a,c))
    (hn : analyticOrderAt (fun z ↦ F (a,z)) c ≠ ⊤) :
    ∃ (P : E → ℂ[X]) (U : E × ℂ → ℂ),
      IsWeierstrassPolynomialAt P a c (analyticOrderNatAt (fun z ↦ F (a,z)) c) ∧
      AnalyticAt ℂ U (a,c) ∧ U (a,c) ≠ 0 ∧
      ∀ᶠ p in 𝓝 (a,c), F p = U p * (P p.1).eval p.2 := by
  obtain ⟨r,h,ha,hi,_⟩ := exists_weierstrassDisc hF hn (Y := fun _ ↦ True) (by simp)
  refine ⟨_, fun p ↦ discUnit (fun w ↦ F (p.1,w)) c r p.2,
    h.isWeierstrassPolynomialAt ha hi, h.analyticAt_discUnit ha (mem_ball_self h.pos),
    (h.discUnit_spec (mem_ball_self h.pos)).1, ?_⟩
  filter_upwards [prod_mem_nhds (h.eventually (fun _ ↦ rfl) ha) (ball_mem_nhds c h.pos)]
    with p hp
  exact ((show IsWeierstrassDisc (fun z ↦ F (p.1,z)) c r from hp.1).discUnit_spec hp.2).2

end ComplexGeometry
