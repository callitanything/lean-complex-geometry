module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import Mathlib.Analysis.Calculus.DSlope

/-!
# Holomorphic division by a coordinate with parameters

The extended difference quotient is holomorphic on each vertical disk.
Cauchy's formula recovers it from an integral over a fixed circle, where
the ordinary quotient is jointly holomorphic.
-/

public section

open Complex Filter Metric Real Set
open scoped ContDiff Topology

namespace ComplexGeometry

section

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  {f : F × ℂ → G} {a : F} {b : ℂ}

/-- Holomorphic slices with jointly holomorphic boundary data are jointly
holomorphic in the interior. There is no continuity assumption inside. -/
theorem analyticAt_of_circle_and_slices {r : ℝ} {w : ℂ} (hw : w ∈ ball b r)
    (hc : ∀ z ∈ sphere b r, AnalyticAt ℂ f (a, z))
    (hs : ∀ᶠ y in 𝓝 a, DifferentiableOn ℂ (fun z ↦ f (y, z)) (closedBall b r)) :
    AnalyticAt ℂ f (a, w) := by
  let k : (F × ℂ) × ℂ → G := fun y ↦ (y.2 - y.1.2)⁻¹ • f (y.1.1, y.2)
  have hk : ∀ z ∈ sphere b |r|, AnalyticAt ℂ k ((a, w), z) := by
    intro z hz
    rw [abs_of_pos (dist_nonneg.trans_lt (mem_ball.mp hw))] at hz
    have hne : z - w ≠ 0 := sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz hw)
    exact ((analyticAt_snd.sub (analyticAt_snd.comp analyticAt_fst)).inv hne).smul
      ((hc z hz).comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl)
  have ha : AnalyticAt ℂ (fun x ↦ (2 * π * I)⁻¹ • ∮ z in C(b, r), k (x, z)) (a, w) :=
    (TauCeti.analyticAt_circleIntegral hk).const_smul
  apply ha.congr
  filter_upwards [continuousAt_fst.eventually hs,
    continuousAt_snd.preimage_mem_nhds (isOpen_ball.mem_nhds hw)] with x hxs hx
  change (2 * π * I)⁻¹ • (∮ z in C(b, r), (z - x.2)⁻¹ • f (x.1, z)) = f x
  rw [hxs.circleIntegral_sub_inv_smul hx, inv_smul_smul₀ two_pi_I_ne_zero]

/-- Joint analyticity of the divided difference, including the hyperplane. -/
theorem analyticAt_dslope_snd (hf : AnalyticAt ℂ f (a, b)) :
    AnalyticAt ℂ (fun x : F × ℂ ↦ dslope (fun z ↦ f (x.1, z)) b x.2) (a, b) := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp hf.eventually_analyticAt
  rw [← closedBall_prod_same] at h
  apply analyticAt_of_circle_and_slices (mem_ball_self hr)
  · intro z hz
    have hn : z ≠ b := sphere_disjoint_ball.ne_of_mem hz (mem_ball_self hr)
    have haz := h (show (a, z) ∈ closedBall a r ×ˢ closedBall b r from
      ⟨mem_closedBall_self hr.le, sphere_subset_closedBall hz⟩)
    have ht : AnalyticAt ℂ (fun x : F × ℂ ↦ (x.2 - b)⁻¹ • (f x - f (x.1, b))) (a, z) :=
      ((analyticAt_snd.sub analyticAt_const).inv (sub_ne_zero.mpr hn)).smul
        (haz.sub (hf.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl))
    apply ht.congr
    filter_upwards [continuousAt_snd.eventually_ne hn] with x hx
    rw [dslope_of_ne _ hx, slope_def_module]
  · filter_upwards [closedBall_mem_nhds a hr] with y hy
    intro z hz
    have hyz := h (show (y, z) ∈ closedBall a r ×ˢ closedBall b r from ⟨hy, hz⟩)
    exact ((hyz.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).dslope b).differentiableAt.differentiableWithinAt

end

/-- A holomorphic germ vanishing on a coordinate hyperplane is divisible
by its defining equation in the ring of holomorphic germs. -/
theorem exists_factor_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {f : F × ℂ → ℂ} {a : F} {b : ℂ}
    (hf : ∀ᶠ x in 𝓝 (a, b), ContDiffAt ℂ ∞ f x)
    (hzero : ∀ᶠ y in 𝓝 a, f (y, b) = 0) :
    ∃ g : F × ℂ → ℂ, (∀ᶠ x in 𝓝 (a, b), ContDiffAt ℂ ∞ g x) ∧
      ∀ᶠ x in 𝓝 (a, b), f x = g x * (x.2 - b) := by
  have ha : AnalyticAt ℂ f (a, b) :=
    DifferentiableOn.analyticAt_of_finiteDimensional
      (s := {x | ContDiffAt ℂ ∞ f x}) (fun y h ↦
        ((show ContDiffAt ℂ ∞ f y from h).differentiableAt (by simp)).differentiableWithinAt) hf
  refine ⟨_, (analyticAt_dslope_snd ha).eventually_analyticAt.mono
    (fun _ h ↦ h.contDiffAt), ?_⟩
  filter_upwards [continuousAt_fst.eventually hzero] with x hx
  simpa [smul_eq_mul, hx, mul_comm] using (sub_smul_dslope (fun z ↦ f (x.1, z)) b x.2).symm

end ComplexGeometry
