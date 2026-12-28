module

public import ComplexGeometry.Topology.Winding.Period

/-!
# Radial projection and the positive turn of two arcs

Positive rescaling preserves the sheet increment on each edge. On the
unit circle a traversal of two successive arcs with total angular
increment two pi has winding number one.
-/

@[expose] public noncomputable section

open CategoryTheory ANNS ANNS.AlgebraicTopology
open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open scoped Simplicial Classical

namespace ComplexGeometry.Singular.Winding

open unitInterval
open ANNS.LineClass

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem turn_pos_mul {f : I → ℂ} (hc : Continuous f) (hf : ∀ t, f t ≠ 0)
    {r : I → ℝ} (hr : Continuous r) (hp : ∀ t, 0 < r t) :
    turn (fun t ↦ (r t : ℂ) * f t) = turn f := by
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  let g : I → ℂˣ := fun t ↦ Units.mk0 (f t) (hf t)
  have hg : Continuous g := Units.continuous_iff.mpr ⟨hc, hc.inv₀ hf⟩
  obtain ⟨L, hL, hExp⟩ := logarithm hg
  let R : I → ℂ := fun t ↦ (Real.log (r t) : ℂ) / period
  have hR : Continuous R := (Complex.continuous_ofReal.comp (hr.log (fun t ↦ (hp t).ne'))).div_const _
  have hRexp (t : I) : (Exp (R t)).val = (r t : ℂ) := by
    change Complex.exp ((Real.log (r t) : ℂ) / period * period) = _
    rw [div_mul_cancel₀ _ period_ne, ← Complex.ofReal_exp, Real.exp_log (hp t)]
  have hGexp (t : I) : (Exp (R t + L t)).val = (r t : ℂ) * f t := by
    rw [exp_add]
    change (Exp (R t)).val * (Exp (L t)).val = _
    rw [hRexp, congrArg Units.val (hExp t)]
    rfl
  have hFexp (t : I) : (Exp (L t)).val = f t := congrArg Units.val (hExp t)
  apply (Int.cast_injective : Function.Injective (fun n : ℤ ↦ (n : ℂ)))
  rw [cast_turn (hR.add hL) hGexp, cast_turn hL hFexp]
  have href (t : I) : reference ((r t : ℂ) * f t) = R t + reference (f t) := by
    simp only [reference, Complex.log_ofReal_mul (hp t) (hf t), R, add_div]
  rw [href 0, href 1]
  simp only [Pi.add_apply]
  ring

theorem periods_pos_mul (f g : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) (hg : ∀ x, g x ≠ 0)
    (r : C(X, ℝ)) (hr : ∀ x, 0 < r x) (h : ∀ x, g x = (r x : ℂ) * f x) :
    periods g hg = periods f hf := by
  have he : cocycle g hg = cocycle f hf := by
    apply Subtype.ext
    funext s
    change turn (g ∘ edgeEquiv X s) = turn (f ∘ edgeEquiv X s)
    have hfun : g ∘ edgeEquiv X s =
        fun t ↦ (r (edgeEquiv X s t) : ℂ) * f (edgeEquiv X s t) := by
      funext t
      exact h _
    rw [hfun]
    exact turn_pos_mul (f.continuous.comp (edgeEquiv X s).continuous)
      (fun t ↦ hf _) (r.continuous.comp (edgeEquiv X s).continuous) (fun t ↦ hr _)
  change simplicialEval (cocycle g hg) = simplicialEval (cocycle f hf)
  rw [he]

private theorem cast_turn_angle (a : I → ℝ) (ha : Continuous a) :
    (turn (fun t ↦ Complex.exp ((a t : ℂ) * Complex.I)) : ℂ) =
      (((a 1 : ℂ) * Complex.I) / period) - (((a 0 : ℂ) * Complex.I) / period) -
      reference (Complex.exp ((a 1 : ℂ) * Complex.I)) +
      reference (Complex.exp ((a 0 : ℂ) * Complex.I)) := by
  let L : I → ℂ := fun t ↦ ((a t : ℂ) * Complex.I) / period
  have hL : Continuous L := ((Complex.continuous_ofReal.comp ha).mul continuous_const).div_const _
  have hExp (t : I) : (Exp (L t)).val = Complex.exp ((a t : ℂ) * Complex.I) := by
    change Complex.exp (((a t : ℂ) * Complex.I) / period * period) = _
    rw [div_mul_cancel₀ _ period_ne]
  exact cast_turn hL hExp

private theorem turns_of_angle_pair (a b : I → ℝ) (ha : Continuous a) (hb : Continuous b)
    (h₁ : Complex.exp ((a 1 : ℂ) * Complex.I) = Complex.exp ((b 0 : ℂ) * Complex.I))
    (h₂ : Complex.exp ((b 1 : ℂ) * Complex.I) = Complex.exp ((a 0 : ℂ) * Complex.I))
    (h : a 1 - a 0 + (b 1 - b 0) = 2 * Real.pi) :
    turn (fun t ↦ Complex.exp ((a t : ℂ) * Complex.I)) +
      turn (fun t ↦ Complex.exp ((b t : ℂ) * Complex.I)) = 1 := by
  apply (Int.cast_injective : Function.Injective (fun n : ℤ ↦ (n : ℂ)))
  push_cast
  rw [cast_turn_angle a ha, cast_turn_angle b hb, h₁, h₂]
  have hh : ((a 1 : ℂ) - (a 0 : ℂ) + ((b 1 : ℂ) - (b 0 : ℂ))) =
      2 * Real.pi := by exact_mod_cast h
  have hperiod : (((a 1 : ℂ) - (a 0 : ℂ) + ((b 1 : ℂ) - (b 0 : ℂ))) * Complex.I) = period := by
    rw [hh]
    rfl
  calc
    _ = (((a 1 : ℂ) - (a 0 : ℂ) + ((b 1 : ℂ) - (b 0 : ℂ))) * Complex.I) / period := by ring
    _ = period / period := by rw [hperiod]
    _ = 1 := div_self period_ne

/-- The winding character on the unit circle of the complex plane. -/
def circlePeriods : FirstHomology (Metric.sphere (0 : ℂ) 1) →ₗ[ℤ] ℤ :=
  periods (ContinuousMap.subtypeVal _) (by
    intro x
    have h : ‖x.val‖ = 1 := by simp
    exact norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero))

/-- Normalize the value of a nonvanishing complex function. -/
def radial (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) : C(X, Metric.sphere (0 : ℂ) 1) :=
  let r : C(X, ℂ) := ⟨fun x ↦ ‖f x‖⁻¹ • f x,
    (f.continuous.norm.inv₀ (fun x ↦ norm_ne_zero_iff.mpr (hf x))).smul f.continuous⟩
  have h : ∀ x, r x ∈ Metric.sphere (0 : ℂ) 1 := fun x ↦ by
    change ‖f x‖⁻¹ • f x ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hf x))]
  ⟨fun x ↦ ⟨r x, h x⟩, r.continuous.subtype_mk h⟩

theorem circlePeriods_map (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0)
    (g : C(X, Metric.sphere (0 : ℂ) 1)) (hg : ∀ x, (g x).val = ‖f x‖⁻¹ • f x)
    (u : FirstHomology X) :
    circlePeriods (FirstHomology.map g u) = periods f hf u := by
  let hcircle : ∀ x : Metric.sphere (0 : ℂ) 1, (ContinuousMap.subtypeVal _) x ≠ 0 := by
    intro x
    have h : ‖x.val‖ = 1 := by simp
    exact norm_ne_zero_iff.mp (h.symm ▸ one_ne_zero)
  change periods (ContinuousMap.subtypeVal _) hcircle (FirstHomology.map g u) = _
  rw [periods_map]
  let r : C(X, ℝ) := ⟨fun x ↦ ‖f x‖⁻¹,
    f.continuous.norm.inv₀ (fun x ↦ norm_ne_zero_iff.mpr (hf x))⟩
  have hr : ∀ x, 0 < r x := fun x ↦ inv_pos.mpr (norm_pos_iff.mpr (hf x))
  have he := periods_pos_mul f ((ContinuousMap.subtypeVal _).comp g) hf
    (fun x ↦ hcircle (g x)) r hr (by
      intro x
      change (g x).val = ((‖f x‖⁻¹ : ℝ) : ℂ) * f x
      simpa only [Complex.real_smul] using hg x)
  exact DFunLike.congr_fun he u

theorem circlePeriods_hurewicz_trans {x y : Metric.sphere (0 : ℂ) 1}
    (p : Path x y) (q : Path y x)
    (a b : I → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hp : ∀ t, (p t).val = Complex.exp ((a t : ℂ) * Complex.I))
    (hq : ∀ t, (q t).val = Complex.exp ((b t : ℂ) * Complex.I))
    (h : a 1 - a 0 + (b 1 - b 0) = 2 * Real.pi) :
    circlePeriods (hurewicz x (.of (.mk (p.trans q)))).toAdd = 1 := by
  let f : C(Metric.sphere (0 : ℂ) 1, ℂ) := ContinuousMap.subtypeVal _
  let hf : ∀ x, f x ≠ 0 := by
    intro x
    have hx : ‖x.val‖ = 1 := by simp
    exact norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
  change periods f hf (hurewicz x (.of (.mk (p.trans q)))).toAdd = 1
  rw [periods_hurewicz_trans]
  have hp' : f ∘ p = fun t ↦ Complex.exp ((a t : ℂ) * Complex.I) := funext hp
  have hq' : f ∘ q = fun t ↦ Complex.exp ((b t : ℂ) * Complex.I) := funext hq
  rw [hp', hq']
  apply turns_of_angle_pair a b ha hb _ _ h
  · calc
      Complex.exp ((a 1 : ℂ) * Complex.I) = (p 1).val := (hp 1).symm
      _ = (q 0).val := by simp
      _ = Complex.exp ((b 0 : ℂ) * Complex.I) := hq 0
  · calc
      Complex.exp ((b 1 : ℂ) * Complex.I) = (q 1).val := (hq 1).symm
      _ = (p 0).val := by simp
      _ = Complex.exp ((a 0 : ℂ) * Complex.I) := hp 0

theorem turn_two_semicircles :
    turn (fun t : I ↦ Complex.exp ((↑(t : ℝ) : ℂ) * Real.pi * Complex.I)) +
      turn (fun t : I ↦ -Complex.exp ((↑(t : ℝ) : ℂ) * Real.pi * Complex.I)) = 1 := by
  let a : I → ℝ := fun t ↦ (t : ℝ) * Real.pi
  let b : I → ℝ := fun t ↦ (t : ℝ) * Real.pi + Real.pi
  have ha : Continuous a := continuous_subtypeVal.mul continuous_const
  have hb : Continuous b := ha.add continuous_const
  have h₁ : Complex.exp ((a 1 : ℂ) * Complex.I) = Complex.exp ((b 0 : ℂ) * Complex.I) := by
    simp [a, b]
  have h₂ : Complex.exp ((b 1 : ℂ) * Complex.I) = Complex.exp ((a 0 : ℂ) * Complex.I) := by
    simp [a, b, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  have hs : a 1 - a 0 + (b 1 - b 0) = 2 * Real.pi := by
    simp [a, b]
    ring
  have hh := turns_of_angle_pair a b ha hb h₁ h₂ hs
  have he : (fun t : I ↦ Complex.exp ((b t : ℂ) * Complex.I)) =
      (fun t : I ↦ -Complex.exp ((↑(t : ℝ) : ℂ) * Real.pi * Complex.I)) := by
    funext t
    simp [b, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I]
  rw [he] at hh
  simpa only [a, Complex.ofReal_mul] using hh

end ComplexGeometry.Singular.Winding
