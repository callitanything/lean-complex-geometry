module

public import ComplexGeometry.Analysis.PuncturedSpace.Hopf
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Hartogs

/-!
# Invariant pluricanonical forms on the punctured cover

For a contraction on a complex vector space of dimension at least two, a holomorphic
coefficient on the punctured cover satisfying the pullback law for a positive power of
the canonical bundle vanishes. There is no linearity or normal form hypothesis.
-/

public section

open Function Set Metric
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- No nonzero positive pluricanonical form on the punctured space is invariant
under a holomorphic contraction preserving punctured space. -/
theorem eq_zero_of_invariant_positive_power
    (hd : 2 ≤ Module.finrank ℂ E) {A : E → E}
    (hA : Differentiable ℂ A) (hAm : MapsTo A {0}ᶜ {0}ᶜ)
    (hAc : ShrinksUnitBall A) {m : ℕ} (hm : 0 < m) {f : E → ℂ}
    (hf : DifferentiableOn ℂ f {0}ᶜ)
    (hinv : ∀ x, x ≠ 0 → f (A x) * jacobian A x ^ m = f x) :
    EqOn f 0 {0}ᶜ := by
  classical
  have hdpos : 0 < Module.finrank ℂ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdpos
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨F, hF, hFf⟩ := TauCeti.exists_differentiable_eqOn_compl_singleton hd (0 : E) hf
  have hiter : ∀ n : ℕ, ∀ x, x ≠ 0 →
      F (A^[n] x) * jacobian A^[n] x ^ m = F x := by
    intro n
    induction n with
    | zero => intro x hx; simp
    | succ n ih =>
      intro x hx
      have hxn : A^[n] x ≠ 0 := by
        have hmap : MapsTo A^[n] {0}ᶜ {0}ᶜ := hAm.iterate n
        exact mem_compl_singleton_iff.mp (hmap (mem_compl_singleton_iff.mpr hx))
      have hstep := hinv (A^[n] x) hxn
      have hFstep : F (A (A^[n] x)) * jacobian A (A^[n] x) ^ m = F (A^[n] x) := by
        rw [hFf (hAm (mem_compl_singleton_iff.mpr hxn)),
          hFf (mem_compl_singleton_iff.mpr hxn)]
        exact hstep
      rw [iterate_succ', jacobian_comp (hA _) ((hA.iterate n) x), mul_pow]
      simp only [Function.comp_apply]
      calc
        F (A (A^[n] x)) * (jacobian A (A^[n] x) ^ m * jacobian A^[n] x ^ m) =
            (F (A (A^[n] x)) * jacobian A (A^[n] x) ^ m) * jacobian A^[n] x ^ m := by ring
        _ = F (A^[n] x) * jacobian A^[n] x ^ m := by rw [hFstep]
        _ = F x := ih x hx
  have hdet : {L : E →L[ℂ] E | ‖L.det‖ < (1 / 2 : ℝ)} ∈ 𝓝 0 := by
    apply (isOpen_lt ContinuousLinearMap.continuous_det.norm continuous_const).mem_nhds
    change ‖LinearMap.det (0 : E →ₗ[ℂ] E)‖ < (1 / 2 : ℝ)
    simp [hdpos.ne']
  obtain ⟨δ, hδ, hδsub⟩ := nhds_basis_closedBall.mem_iff.mp hdet
  let R : ℝ := min (1 / 2) (δ / 4)
  have hR : 0 < R := lt_min (by norm_num) (by positivity)
  have hRhalf : R ≤ 1 / 2 := min_le_left _ _
  have hRδ : R ≤ δ / 4 := min_le_right _ _
  unfold ShrinksUnitBall at hAc
  obtain ⟨n, hn⟩ := hAc R hR
  let T := A^[n]
  have hTd : Differentiable ℂ T := hA.iterate n
  have hTball : MapsTo T (closedBall 0 1) (closedBall 0 R) :=
    hn.mono Subset.rfl ball_subset_closedBall
  have hmap (z : E) (hz : z ∈ closedBall 0 (1 / 2)) :
      MapsTo T (ball z (1 / 2)) (closedBall (T z) (2 * R)) := by
    intro w hw
    have hw1 : w ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      have hwz : ‖w - z‖ < 1 / 2 := mem_ball_iff_norm.mp hw
      have hwbound : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
        simpa using (norm_add_le (w - z) z)
      linarith
    have hz1 : z ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      linarith
    have hwT := hTball hw1
    have hzT := hTball hz1
    rw [mem_closedBall_zero_iff] at hwT hzT
    rw [mem_closedBall_iff_norm]
    have hsum := (norm_sub_le (T w) (T z)).trans (add_le_add hwT hzT)
    linarith
  have hjbound (z : E) (hz : z ∈ closedBall 0 (1 / 2)) :
      ‖jacobian T z‖ < (1 / 2 : ℝ) := by
    have hb := Complex.norm_fderiv_le_div_of_mapsTo_ball hTd.differentiableOn (hmap z hz)
      (show (0 : ℝ) < 1 / 2 by norm_num)
    have hbδ : ‖fderiv ℂ T z‖ ≤ δ := by linarith
    exact hδsub (mem_closedBall_zero_iff.mpr hbδ)
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨zmax, hzmax, hmax⟩ := (isCompact_closedBall (0 : E) (1 / 2)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ hF.continuous.norm.continuousOn
  let C : ℝ := ‖F zmax‖
  have hC : 0 ≤ C := norm_nonneg _
  have hbound (z : E) (hz : z ∈ closedBall 0 (1 / 2)) (hz0 : z ≠ 0) :
      ‖F z‖ ≤ C / 2 := by
    have hz1 : z ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      linarith
    have hTz : T z ∈ closedBall (0 : E) (1 / 2) :=
      closedBall_subset_closedBall hRhalf (hTball hz1)
    have hFbound : ‖F (T z)‖ ≤ C := hmax hTz
    have hj : ‖jacobian T z‖ ^ m ≤ (1 / 2 : ℝ) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [hk, pow_succ']
      have hp : ‖jacobian T z‖ ^ k ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (by linarith [hjbound z hz])
      have hh := mul_le_of_le_one_right (norm_nonneg (jacobian T z)) hp
      linarith [hjbound z hz]
    have hnorm := congrArg norm (hiter n z hz0)
    change ‖F (T z) * jacobian T z ^ m‖ = ‖F z‖ at hnorm
    rw [norm_mul, norm_pow] at hnorm
    have hmul := mul_le_mul hFbound hj (pow_nonneg (norm_nonneg _) _) hC
    rw [← hnorm]
    nlinarith
  have hzero : ‖F 0‖ ≤ C / 2 := by
    apply le_of_tendsto (hF.continuous.norm.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : E) ≤ 𝓝 0))
    have hb : ∀ᶠ z in 𝓝 (0 : E), z ∈ ball (0 : E) (1 / 2) :=
      ball_mem_nhds _ (by norm_num)
    filter_upwards [self_mem_nhdsWithin, hb.filter_mono nhdsWithin_le_nhds] with z hz0 hz
    exact hbound z (ball_subset_closedBall hz) (mem_compl_singleton_iff.mp hz0)
  have hmaxhalf : C ≤ C / 2 := by
    by_cases hz : zmax = 0
    · simpa [C, hz] using hzero
    · exact hbound zmax hzmax hz
  have hC0 : C = 0 := by linarith
  have hlocal : ∀ z ∈ ball (0 : E) (1 / 2), F z = 0 := by
    intro z hz
    have hle : ‖F z‖ ≤ C := hmax (ball_subset_closedBall hz)
    apply norm_eq_zero.mp
    linarith [norm_nonneg (F z)]
  have hFa : AnalyticOnNhd ℂ F Set.univ := hF.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  have hevent : F =ᶠ[𝓝 (0 : E)] (0 : E → ℂ) := by
    have hb : ∀ᶠ z in 𝓝 (0 : E), z ∈ ball (0 : E) (1 / 2) :=
      ball_mem_nhds _ (by norm_num)
    filter_upwards [hb] with z hz
    exact hlocal z hz
  have hFzero : F = 0 := hFa.eq_of_eventuallyEq analyticOnNhd_const hevent
  intro x hx
  rw [← hFf hx, hFzero]

end ComplexGeometry
