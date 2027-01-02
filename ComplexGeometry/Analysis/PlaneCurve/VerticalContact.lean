module

public import ComplexGeometry.Analysis.PlaneCurve.VerticalTransform
public import ComplexGeometry.Analysis.PlaneCurve.VerticalCenter

/-!
# The unique direction of persistent multiplicity and the drop in contact
-/

@[expose] public noncomputable section

open Filter Set Metric Complex Real
open scoped Topology

namespace ComplexGeometry

variable {F G : ℂ × ℂ → ℂ} {z : ℂ} {m n j : ℕ}

namespace IsPlaneTransformAt

theorem exists_axis_factor (h : IsPlaneTransformAt F G (m+1) z)
    (hf : IsVerticallyCentered F m) :
    ∃ U : ℂ × ℂ → ℂ, AnalyticAt ℂ U (0,z) ∧ U (0,z) ≠ 0 ∧
      ∀ᶠ p in 𝓝 (0,z), verticalDeriv m G p = U p * p.2 := by
  obtain ⟨V,hV,hn,hv⟩ := hf.exists_factor
  let B : ℂ × ℂ → ℂ × ℂ := fun p ↦ (p.1,p.1*p.2)
  have hb : AnalyticAt ℂ B (0,z) := analyticAt_fst.prod (analyticAt_fst.mul analyticAt_snd)
  have hz : B (0,z) = (0,0) := by simp [B]
  have ha := hV.comp_of_eq hb hz
  refine ⟨V ∘ B,ha,by simpa only [Function.comp_apply,hz] using hn,?_⟩
  refine eventually_eq_of_eq_off_fst (analyticAt_verticalDeriv h.analytic m)
    (ha.mul analyticAt_snd) ?_
  have ht : Tendsto B (𝓝 (0,z)) (𝓝 (0,0)) := hz ▸ hb.continuousAt.tendsto
  filter_upwards [ht.eventually hv,h.verticalDeriv_eq hf.analytic (Nat.le_succ m)]
    with p hp he hx
  apply mul_left_cancel₀ hx
  change p.1 * verticalDeriv m G p = p.1 * (V (B p) * p.2)
  rw [Nat.add_sub_cancel_left,pow_one] at he
  rw [← he, mul_left_comm]
  exact hp

theorem slope_eq_zero (h : IsPlaneTransformAt F G (m+1) z)
    (hf : IsVerticallyCentered F m) (hg : ↑(m+1 : ℕ) ≤ verticalOrder G (0,z)) :
    z = 0 := by
  obtain ⟨U,_,hu,he⟩ := h.exists_axis_factor hf
  have hz := (le_verticalOrder_iff h.analytic).mp hg m (Nat.lt_succ_self m)
  exact (mul_eq_zero.mp (he.self_of_nhds.symm.trans hz)).resolve_left hu

theorem isVerticallyCentered (h : IsPlaneTransformAt F G (m+1) 0)
    (hf : IsVerticallyCentered F m) (hg : ↑(m+1 : ℕ) ≤ verticalOrder G (0,0)) :
    IsVerticallyCentered G m := by
  refine ⟨h.analytic, le_antisymm (verticalOrder_le_of_ne_zero h.analytic ?_) hg,?_⟩
  · have he := (h.verticalDeriv_eq hf.analytic (le_refl _)).self_of_nhds
    simp only [mul_zero, tsub_self, pow_zero, one_mul] at he
    rw [← he]
    exact ((verticalOrder_eq_iff hf.analytic).mp hf.order).2
  · obtain ⟨U,_,_,he⟩ := h.exists_axis_factor hf
    have ht : Tendsto (fun x : ℂ ↦ (x,(0 : ℂ))) (𝓝 0) (𝓝 (0,0)) :=
      continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [ht.eventually he] with x hx
    simpa using hx

theorem verticalContact_eq (h : IsPlaneTransformAt F G n 0)
    (hf : AnalyticAt ℂ F (0,0)) (hj : j ≤ n) :
    verticalContact F j = ↑(n-j) + verticalContact G j := by
  have ht : Tendsto (fun x : ℂ ↦ (x,(0 : ℂ))) (𝓝 0) (𝓝 (0,0)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have he : (fun x ↦ verticalDeriv j F (x,0)) =ᶠ[𝓝 0]
      (id ^ (n-j) : ℂ → ℂ) * (fun x ↦ verticalDeriv j G (x,0)) := by
    filter_upwards [ht.eventually (h.verticalDeriv_eq hf hj)] with x hx
    simpa using hx
  have hg : AnalyticAt ℂ (fun x ↦ verticalDeriv j G (x,0)) 0 :=
    (analyticAt_verticalDeriv h.analytic j).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  unfold verticalContact
  rw [analyticOrderAt_congr he, analyticOrderAt_mul (analyticAt_id.pow _) hg,
    analyticOrderAt_pow analyticAt_id, analyticOrderAt_id,nsmul_eq_mul,mul_one]

theorem exists_lt_contact (h : IsPlaneTransformAt F G n 0)
    (hf : AnalyticAt ℂ F (0,0)) (hj : j < n)
    {k : ℕ} (hk : verticalContact F j = k) :
    ∃ l < k, verticalContact G j = l := by
  rw [h.verticalContact_eq hf hj.le] at hk
  cases hv : verticalContact G j with
  | top => simp [hv] at hk
  | coe l =>
    rw [hv, ← Nat.cast_add] at hk
    have := Nat.cast_injective (R := ℕ∞) hk
    exact ⟨l,by omega,rfl⟩

end IsPlaneTransformAt

end ComplexGeometry
