module

public import ComplexGeometry.Topology.Winding.Basic

@[expose] public section

open ANNS.LineClass ComplexGeometry.Singular.Winding unitInterval
namespace IndexInterop
noncomputable section

theorem no_increment {f : I → ℂ} (hc : Continuous f) (hs : ∀ t, f t ∈ Complex.slitPlane) :
    turn f = 0 := by
  have h : Continuous (fun t ↦ reference (f t)) := (hc.clog hs).div_const period
  apply Int.cast_injective (α := ℂ)
  rw [cast_turn h (fun t ↦ exp_reference (Complex.slitPlane_ne_zero (hs t))), Int.cast_zero]
  ring

theorem slit_increment {f : I → ℂ} (hc : Continuous f) (hs : ∀ t, -f t ∈ Complex.slitPlane)
    (h0 : (f 0).im < 0) (h1 : 0 < (f 1).im) : turn f = -1 := by
  let g := fun t ↦ reference (-f t) + 1 / 2
  have h : Continuous g := (hc.neg.clog hs).div_const period |>.add continuous_const
  have he (t : I) : (Exp (g t)).val = f t := by
    have hw : (Exp (1 / 2)).val = -1 := by
      change Complex.exp (1 / 2 * period) = -1
      rw [show 1 / 2 * period = Real.pi * Complex.I by unfold period; ring]
      exact Complex.exp_pi_mul_I
    dsimp only [g]
    rw [ANNS.LineClass.exp_add, Units.val_mul,
      exp_reference (Complex.slitPlane_ne_zero (hs t)), hw]
    ring
  have ha : Complex.log (-f 0) = Complex.log (f 0) + Real.pi * Complex.I := by
    rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg h0,
      Complex.ofReal_add]
    ring
  have hb : Complex.log (-f 1) = Complex.log (f 1) - Real.pi * Complex.I := by
    rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h1,
      Complex.ofReal_sub]
    ring
  apply Int.cast_injective (α := ℂ)
  rw [cast_turn h he]
  dsimp only [g, reference]
  rw [ha, hb, Int.cast_neg, Int.cast_one]
  field_simp [period_ne]
  unfold period
  ring

end
end IndexInterop
