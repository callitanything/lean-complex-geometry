module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compactness of smoothing on a compact translation quotient
-/

public section

open MeasureTheory Topology
open scoped ContDiff
open scoped Convolution

namespace ComplexGeometry

private theorem smoothing_integral_continuous {T : Type*} [TopologicalSpace T]
    (p : ℂ → T) (hp : Continuous p) (K : ℂ → ℝ) (hk : Continuous K)
    (hK : HasCompactSupport K) (f : C(T, ℂ)) :
    Continuous (fun z ↦ ∫ t : ℂ, K t • f (p (z - t))) := by
  have hf : Continuous (fun x : ℂ ↦ f (p x)) := f.continuous.comp hp
  have hfi : LocallyIntegrable (fun x : ℂ ↦ f (p x)) volume := hf.locallyIntegrable
  have h := hK.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hk hfi
  exact h

private theorem smoothing_integrand_integrable {T : Type*} [TopologicalSpace T]
    (p : ℂ → T) (hp : Continuous p) (K : ℂ → ℝ) (hk : Continuous K)
    (hK : HasCompactSupport K) (f : C(T, ℂ)) (z : ℂ) :
    Integrable (fun t : ℂ ↦ K t • f (p (z - t))) := by
  have hf : Continuous (fun x : ℂ ↦ f (p x)) := f.continuous.comp hp
  exact hK.convolutionExists_left_of_continuous_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hk.locallyIntegrable hf z

private theorem smoothing_integral_norm_le {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (p : ℂ → T) (K : ℂ → ℝ) (hk : Continuous K) (hK : HasCompactSupport K)
    (f : C(T, ℂ)) (z : ℂ) :
    ‖∫ t : ℂ, K t • f (p (z - t))‖ ≤ (∫ t : ℂ, ‖K t‖) * ‖f‖ := by
  have hki : Integrable K := hk.integrable_of_hasCompactSupport hK
  calc
    ‖∫ t : ℂ, K t • f (p (z - t))‖ ≤ ∫ t : ℂ, ‖K t‖ * ‖f‖ := by
      apply norm_integral_le_of_norm_le (hki.norm.mul_const ‖f‖)
      filter_upwards [] with t
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
    _ = (∫ t : ℂ, ‖K t‖) * ‖f‖ := integral_mul_const _ _

private theorem smoothing_deriv_norm_le {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (p : ℂ → T) (hp : Continuous p) (K : ℂ → ℝ) (hk : ContDiff ℝ 1 K)
    (hK : HasCompactSupport K) (f : C(T, ℂ)) (z : ℂ) :
    ‖fderiv ℝ (fun x ↦ ∫ t : ℂ, K t • f (p (x - t))) z‖ ≤
      (∫ t : ℂ, ‖fderiv ℝ K t‖) * ‖f‖ := by
  have hfi : LocallyIntegrable (fun x : ℂ ↦ f (p x)) volume :=
    (f.continuous.comp hp).locallyIntegrable
  have hdiff := hK.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hk hfi z
  have hki : Integrable (fun t : ℂ ↦ ‖fderiv ℝ K t‖) :=
    ((hk.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hK.fderiv ℝ)).norm
  change ‖fderiv ℝ (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun x ↦ f (p x))) z‖ ≤ _
  rw [hdiff.fderiv]
  change ‖∫ t : ℂ, (ContinuousLinearMap.precompL ℂ (ContinuousLinearMap.lsmul ℝ ℝ))
    (fderiv ℝ K t) (f (p (z - t)))‖ ≤ _
  calc
    _ ≤ ∫ t : ℂ, ‖fderiv ℝ K t‖ * ‖f‖ := by
      apply norm_integral_le_of_norm_le (hki.mul_const ‖f‖)
      filter_upwards [] with t
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      intro u
      rw [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, norm_smul]
      calc
        ‖(fderiv ℝ K t) u‖ * ‖f (p (z - t))‖ ≤
            (‖fderiv ℝ K t‖ * ‖u‖) * ‖f‖ :=
          mul_le_mul ((fderiv ℝ K t).le_opNorm u) (f.norm_coe_le_norm _)
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (‖fderiv ℝ K t‖ * ‖f‖) * ‖u‖ := by ring
    _ = (∫ t : ℂ, ‖fderiv ℝ K t‖) * ‖f‖ := integral_mul_const _ _

theorem exists_compact_smoothing {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [T2Space T] (p : ℂ → T) (hp : IsOpenMap p) (hc : Continuous p) (hs : Function.Surjective p)
    (he : ∀ x y, p x = p y → ∀ t, p (x - t) = p (y - t))
    (K : ℂ → ℝ) (hk : ContDiff ℝ 1 K) (hK : HasCompactSupport K) :
    ∃ A : C(T, ℂ) →L[ℂ] C(T, ℂ), IsCompactOperator A ∧
      ∀ f z, A f (p z) = ∫ t : ℂ, K t • f (p (z - t)) := by
  classical
  obtain ⟨s, hsp⟩ := hs.hasRightInverse
  let raw : C(T, ℂ) → ℂ → ℂ := fun f z ↦ ∫ t : ℂ, K t • f (p (z - t))
  have raw_eq (f : C(T, ℂ)) {x y : ℂ} (hxy : p x = p y) : raw f x = raw f y := by
    apply integral_congr_ae
    filter_upwards [] with t
    rw [he x y hxy t]
  let D : C(T, ℂ) → C(T, ℂ) := fun f ↦
    ⟨fun y ↦ raw f (s y), (hp.isQuotientMap hc hs).continuous_iff.mpr (by
      have h : (fun y ↦ raw f (s y)) ∘ p = raw f := by
        funext z
        exact raw_eq f (hsp (p z))
      rw [h]
      exact smoothing_integral_continuous p hc K hk.continuous hK f)⟩
  have hD (f : C(T, ℂ)) (z : ℂ) : D f (p z) = raw f z := raw_eq f (hsp (p z))
  let L : C(T, ℂ) →ₗ[ℂ] C(T, ℂ) :=
    { toFun := D
      map_add' := by
        intro f g
        ext y
        obtain ⟨z, rfl⟩ := hs y
        simp only [hD, add_apply, raw]
        rw [← integral_add (smoothing_integrand_integrable p hc K hk.continuous hK f z)
          (smoothing_integrand_integrable p hc K hk.continuous hK g z)]
        congr 1
        funext t
        simp [smul_add]
      map_smul' := by
        intro c f
        ext y
        obtain ⟨z, rfl⟩ := hs y
        simp only [hD, smul_apply, RingHom.id_apply, raw]
        rw [← integral_smul]
        congr 1
        funext t
        simp [smul_eq_mul, mul_left_comm] }
  let C : ℝ := ∫ t : ℂ, ‖K t‖
  have hC : 0 ≤ C := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hbound (f : C(T, ℂ)) : ‖L f‖ ≤ C * ‖f‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg _))).mpr
    intro y
    obtain ⟨z, rfl⟩ := hs y
    change ‖D f (p z)‖ ≤ C * ‖f‖
    rw [hD]
    exact smoothing_integral_norm_le p K hk.continuous hK f z
  let A : C(T, ℂ) →L[ℂ] C(T, ℂ) := L.mkContinuous C hbound
  let D' : ℝ := ∫ t : ℂ, ‖fderiv ℝ K t‖
  have hD' : 0 ≤ D' := integral_nonneg (fun _ ↦ norm_nonneg _)
  let M : NNReal := ⟨D' + 1, by positivity⟩
  have hM : 0 < (M : ℝ) := by change 0 < D' + 1; linarith
  have hlip (f : C(T, ℂ)) (hf : ‖f‖ ≤ 1) : LipschitzWith M (raw f) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    · have hfi : LocallyIntegrable (fun x : ℂ ↦ f (p x)) volume :=
        (f.continuous.comp hc).locallyIntegrable
      have hd := hK.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        hk hfi
      exact hd.differentiable (by simp)
    · intro z
      change ‖fderiv ℝ (raw f) z‖ ≤ (M : ℝ)
      calc
        _ ≤ D' * ‖f‖ := smoothing_deriv_norm_le p hc K hk hK f z
        _ ≤ D' := by nlinarith
        _ ≤ (M : ℝ) := by change D' ≤ D' + 1; linarith
  refine ⟨A, ?_, ?_⟩
  · let e := ContinuousMap.isometryEquivBoundedOfCompact T ℂ
    let R : Set (BoundedContinuousFunction T ℂ) := (fun f : C(T, ℂ) ↦ e (A f)) '' Metric.closedBall 0 1
    have hRange (g : BoundedContinuousFunction T ℂ) (y : T) (hg : g ∈ R) : g y ∈ Metric.closedBall 0 C := by
      obtain ⟨f, hf, rfl⟩ := hg
      have hf' : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
      have hb : ‖A f‖ ≤ C := by
        change ‖L f‖ ≤ C
        have h := hbound f
        nlinarith [norm_nonneg f]
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖A f y‖ ≤ C
      exact (A f).norm_coe_le_norm y |>.trans hb
    have hEqui : Equicontinuous ((↑) : R → T → ℂ) := by
      intro y
      obtain ⟨x, rfl⟩ := hs y
      apply Metric.equicontinuousAt_iff_pair.mpr
      intro ε hε
      let δ := ε / (3 * (M : ℝ))
      have hδ : 0 < δ := div_pos hε (by positivity)
      refine ⟨p '' Metric.ball x δ, (hp _ Metric.isOpen_ball).mem_nhds ⟨x, by simpa using hδ, rfl⟩, ?_⟩
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ ⟨g, ⟨f, hf, rfl⟩⟩
      have hf' : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
      change dist (A f (p x₁)) (A f (p x₂)) < ε
      change dist (D f (p x₁)) (D f (p x₂)) < ε
      rw [hD, hD]
      have hdist : dist x₁ x₂ < 2 * δ := by
        have htri := dist_triangle x₁ x x₂
        have hx₁' : dist x₁ x < δ := hx₁
        have hx₂' : dist x₂ x < δ := hx₂
        rw [dist_comm x x₂] at htri
        linarith
      have hl := (hlip f hf').dist_le_mul x₁ x₂
      have heq : (M : ℝ) * (2 * δ) < ε := by
        dsimp [δ]
        field_simp
        nlinarith
      exact lt_of_le_of_lt hl (lt_trans (mul_lt_mul_of_pos_left hdist hM) heq)
    have hcomp : IsCompact (closure R) :=
      BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 C) (isCompact_closedBall _ _) R hRange hEqui
    apply (isCompactOperator_iff_exists_mem_nhds_image_subset_compact A).mpr
    refine ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 (by norm_num),
      e.symm '' closure R, hcomp.image e.symm.continuous, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨e (A f), subset_closure ⟨f, hf, rfl⟩, e.symm_apply_apply (A f)⟩
  · intro f z
    exact hD f z

end ComplexGeometry
