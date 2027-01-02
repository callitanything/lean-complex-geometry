module

public import ComplexGeometry.Analysis.Disc.Root.DiscProjection
import ComplexGeometry.Analysis.ZeroSet.LineZeros
import ComplexGeometry.Analysis.Disc.Root.DiscStability

/-!
# Local paths through a point of a complex hypersurface
-/

public section

open Set Filter Metric
open scoped Topology

namespace ComplexGeometry

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [Finite ι]

/-- A nonzero vertical germ permits induction on the space of parameters.
All tests live on the base and are analytic there, even at the collision. -/
theorem eventually_joined_of_isolated_slice {a : E} {c : ℂ} {F : E × ℂ → ℂ}
    {G : ι → E × ℂ → ℂ} (hF : AnalyticAt ℂ F (a,c))
    (hG : ∀ i, AnalyticAt ℂ (G i) (a,c))
    (h₀ : F (a,c) = 0) (hi : ∀ᶠ z in 𝓝[≠] c, F (a,z) ≠ 0)
    (ih : ∀ (r : ℝ) (d : ℕ), (∀ i, AnalyticAt ℂ (discProjectionTests F G c r d i) a) →
      HasVanishingPathsAt (discProjectionTests F G c r d) a)
    {V : Set (E × ℂ)} (hv : V ∈ 𝓝 (a,c)) :
    ∀ᶠ q in 𝓝 (a,c), F q = 0 → JoinedPreservingZeros G V (a,c) q := by
  have he : ∀ᶠ q in 𝓝 (a,c), q ∈ V ∧ AnalyticAt ℂ F q ∧ (∀ i, AnalyticAt ℂ (G i) q) ∧
      (q.2 ≠ c → F (a,q.2) ≠ 0) := by
    refine (eventually_mem_set.mpr hv).and (hF.eventually_analyticAt.and
      ((eventually_all.mpr fun i ↦ (hG i).eventually_analyticAt).and ?_))
    exact (show Tendsto Prod.snd (𝓝 (a,c)) (𝓝 c) from continuousAt_snd).eventually
      (p := fun z ↦ z ≠ c → F (a,z) ≠ 0) (eventually_nhdsWithin_iff.mp hi)
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp he
  rw [← closedBall_prod_same] at hsub
  have ha := mem_closedBall_self (x := a) hr.le
  have hA (z) (hz : z ∈ closedBall c r) : AnalyticAt ℂ F (a,z) := (hsub ⟨ha,hz⟩).2.1
  have hu (z) (hz : z ∈ closedBall c r) (he : F (a,z) = 0) : z = c :=
    of_not_not fun hn ↦ (hsub (show (a,z) ∈ closedBall a r ×ˢ closedBall c r from
      ⟨ha,hz⟩)).2.2.2 hn he
  have H : IsWeierstrassDisc (fun z ↦ F (a,z)) c r := by
    refine ⟨hr, fun z hz ↦ (hA z hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
      fun z hz he ↦ ?_⟩
    exact sphere_disjoint_ball.ne_of_mem hz (mem_ball_self hr)
      (hu z (sphere_subset_closedBall hz) he)
  let U := {x ∈ closedBall a r | ∃ H' : IsWeierstrassDisc (fun z ↦ F (x,z)) c r,
    H'.degree ≤ H.degree}
  have hU : U ∈ 𝓝 a := by
    filter_upwards [closedBall_mem_nhds _ hr, H.eventually_degree_eq hA] with x hx hh
    obtain ⟨H',he'⟩ := hh
    exact ⟨hx,H',he'.le⟩
  have hp := ih r H.degree (analyticAt_discProjectionTests hr
    (fun z hz ↦ hA z (sphere_subset_closedBall hz)) H.boundary
    (fun i z hz ↦ (hsub ⟨ha,sphere_subset_closedBall hz⟩).2.2.1 i)) U hU
  have hq := prod_mem_nhds hp (closedBall_mem_nhds c hr)
  filter_upwards [hq] with q hq' he'
  exact joinedPreservingZeros_of_discProjectionTests hq'.1 (fun _ hx ↦ hx.2)
    (fun _ hx _ hz ↦ (hsub ⟨hx.1,hz⟩).2.1)
    (fun _ hx _ hz ↦ (hsub ⟨hx.1,hz⟩).2.2.1)
    (fun _ h ↦ (hsub ⟨h.1.1,h.2⟩).1) h₀ hu hq'.2 he'

universe u v

private theorem vanishing_paths_induction (d : ℕ) :
    ∀ {P : Type u} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P],
      Module.finrank ℂ P ≤ d → ∀ {κ : Type v} [Finite κ] {G : κ → P → ℂ} {x : P},
        (∀ i, AnalyticAt ℂ (G i) x) → HasVanishingPathsAt G x := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P _ _ _ hdim κ _ G x hG
    apply hasVanishingPathsAt_of_hypersurfaces hG
    intro i hx hn V hv
    obtain ⟨Q,e,hQ,hi⟩ := exists_isolated_direction (hG i) hx hn
    let l : Q × ℂ → P := fun q ↦ x + e q
    have he : l (0,0) = x := by
      change x + e 0 = x
      rw [map_zero, add_zero]
    have hl : Continuous l := continuous_const.add e.continuous
    have ha (j : κ) : AnalyticAt ℂ (G j ∘ l) (0,0) :=
      (hG j).comp_of_eq (analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)) he
    have h₀ : (G i ∘ l) (0,0) = 0 := by rw [Function.comp_apply, he, hx]
    have hV : l ⁻¹' V ∈ 𝓝 ((0 : Q), (0 : ℂ)) :=
      hl.continuousAt.preimage_mem_nhds (by rwa [he])
    have h := eventually_joined_of_isolated_slice (G := fun j ↦ G j ∘ l)
      (ha i) ha h₀ hi (fun _ _ ↦ ih (Module.finrank ℂ Q) (hQ.trans_le hdim) le_rfl) hV
    have h' : Tendsto (fun y ↦ e.symm (y - x)) (𝓝 x) (𝓝 ((0 : Q), (0 : ℂ))) := by
      have ht := (e.symm.continuous.comp (continuous_id.sub continuous_const)).tendsto x
        (f := fun y ↦ e.symm (y - x))
      change Tendsto _ _ (𝓝 (0 : Q × ℂ))
      simpa only [sub_self, map_zero] using ht
    filter_upwards [h'.eventually h] with y hy hz
    have hey : l (e.symm (y - x)) = y := by simp [l]
    have hxy := JoinedPreservingZeros.map (G := G) (f := l)
      (hy (by rw [Function.comp_apply, hey, hz])) hl
    rwa [he, hey] at hxy

/-- Near a point of a complex vector space, each point can be reached
inside any prescribed neighborhood by a path on which the same tests
vanish as at its endpoint, except possibly at the initial parameter. -/
theorem hasVanishingPathsAt {G : ι → E → ℂ} {x : E} (hG : ∀ i, AnalyticAt ℂ (G i) x) :
    HasVanishingPathsAt G x := vanishing_paths_induction _ le_rfl hG

end ComplexGeometry
