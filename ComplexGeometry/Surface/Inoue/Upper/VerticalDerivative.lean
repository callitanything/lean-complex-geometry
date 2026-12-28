module

public import ComplexGeometry.Surface.Inoue.Upper.Coefficient
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The derivative along the complex lines in the upper half-plane product
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.InouePlane

def verticalDeriv (f : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ :=
  deriv (fun z : ℂ ↦ f (x.1, z)) x.2

variable {f : ℂ × ℂ → ℂ} (hf : ∀ x : InouePlane, DifferentiableAt ℂ f x.val)

include hf

theorem differentiableAt_verticalDeriv (x : InouePlane) :
    DifferentiableAt ℂ (verticalDeriv f) x.val := by
  have hd : DifferentiableOn ℂ f inoueDomain := fun y hy =>
    (hf ⟨y, hy⟩).differentiableWithinAt
  have ha := hd.analyticOnNhd_of_finiteDimensional inoueDomain.isOpen
  have hf' : DifferentiableAt ℂ (fderiv ℂ f) x.val := (ha.fderiv x.val x.property).differentiableAt
  have hv : DifferentiableAt ℂ (fun y => fderiv ℂ f y (0, 1)) x.val :=
    (ContinuousLinearMap.apply ℂ ℂ (0, 1)).differentiableAt.comp x.val hf'
  apply hv.congr_of_eventuallyEq
  filter_upwards [inoueDomain.isOpen.mem_nhds x.property] with y hy
  have hh := (hf ⟨y, hy⟩).hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)
  have he := hh.hasDerivAt.deriv
  change deriv (fun z : ℂ => f (y.1, z)) y.2 = _
  convert he using 1
  · congr 1
  · simp

theorem verticalDeriv_smul (g : UpperAffine) {r s t : ℂ}
    (he : ∀ x : InouePlane, f (g • x).val = r * f x.val + s * x.val.1 + t)
    (x : InouePlane) : g.r * verticalDeriv f (g • x).val = r * verticalDeriv f x.val := by
  let L : ℂ → ℂ := fun z => g.r * z + g.s * x.val.1 + g.t
  let U : ℂ → ℂ := fun z => f ((g • x).val.1, z)
  let V : ℂ → ℂ := fun z => f (x.val.1, z)
  have heq : U ∘ L = fun z => r * V z + s * x.val.1 + t := by
    funext z
    have hh := he ⟨(x.val.1, z), x.property⟩
    simpa [U, V, L, val_smul, UpperAffine.affine, AffineFibreMap.apply, add_assoc] using hh
  have hU : DifferentiableAt ℂ U (L x.val.2) := by
    have hh := hf (g • x)
    have hl : L x.val.2 = (g • x).val.2 := by
      simp [L, val_smul, UpperAffine.affine, AffineFibreMap.apply, add_assoc]
    rw [hl]
    exact hh.comp ((g • x).val.2) ((differentiableAt_const _).prodMk differentiableAt_id)
  have hV : DifferentiableAt ℂ V x.val.2 :=
    (hf x).comp x.val.2 ((differentiableAt_const _).prodMk differentiableAt_id)
  have hL : HasDerivAt L g.r x.val.2 := by
    have hh := (((hasDerivAt_id x.val.2).const_mul g.r).add_const
      (g.s * x.val.1)).add_const g.t
    convert hh using 1 <;> simp [L]
  have hleft := (hU.hasDerivAt.comp _ hL)
  have hright : HasDerivAt (fun z => r * V z + s * x.val.1 + t)
      (r * deriv V x.val.2) x.val.2 := by
    convert ((hV.hasDerivAt.const_mul r).add_const _).add_const _ using 1
  have he' := hleft.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => (congrFun heq z).symm))
  have hh := he'.unique hright
  have hl : L x.val.2 = (g • x).val.2 := by
    simp [L, val_smul, UpperAffine.affine, AffineFibreMap.apply, add_assoc]
  simpa [U, V, verticalDeriv, hl, mul_comm] using hh

theorem affine_of_verticalDeriv_eq {c : ℂ}
    (h : ∀ x : InouePlane, verticalDeriv f x.val = c)
    (x : InouePlane) : f x.val = c * x.val.2 + f (x.val.1, 0) := by
  let F : ℂ → ℂ := fun z => f (x.val.1, z) - c * z
  have hd (z : ℂ) : DifferentiableAt ℂ (fun z : ℂ => f (x.val.1, z)) z :=
    (hf ⟨(x.val.1, z), x.property⟩).comp z
      ((differentiableAt_const x.val.1).prodMk differentiableAt_id)
  have hF : Differentiable ℂ F := fun z => (hd z).sub ((differentiableAt_const c).mul differentiableAt_id)
  have hz (z : ℂ) : deriv F z = 0 := by
    have hh := h ⟨(x.val.1, z), x.property⟩
    change deriv (fun t : ℂ => f (x.val.1, t)) z = c at hh
    have hd' := (hd z).hasDerivAt.sub ((hasDerivAt_id z).const_mul c)
    have he : HasDerivAt F (deriv (fun t : ℂ => f (x.val.1, t)) z - c) z := by
      convert hd' using 1
      · funext t; rfl
      · simp
    rw [he.deriv, hh, sub_self]
  have hc := is_const_of_deriv_eq_zero hF hz x.val.2 0
  dsimp [F] at hc
  simp only [mul_zero, sub_zero] at hc
  linear_combination hc

end ComplexGeometry.InouePlane
