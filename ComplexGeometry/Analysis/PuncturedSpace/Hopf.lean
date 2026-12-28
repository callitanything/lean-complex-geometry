module

public import ComplexGeometry.Analysis.PuncturedSpace.Punctured
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The determinant of a contracting generator

The dynamical definition only requires some iterate to send the closed unit ball into
each prescribed neighbourhood. Schwarz's lemma then bounds the derivatives of those
iterates at zero. This avoids a choice of normal form and any spectral hypothesis.

A comparison of punctured covers carrying generators to generators, possibly with
inversion, preserves the complex Jacobian determinant at the fixed point.
-/

@[expose] public noncomputable section

open Function Metric Set
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Complex determinant of the derivative in the given vector space. -/
def jacobian (f : E → E) (x : E) : ℂ := (fderiv ℂ f x).det

theorem jacobian_comp {f g : E → E} {x : E}
    (hg : DifferentiableAt ℂ g (f x)) (hf : DifferentiableAt ℂ f x) :
    jacobian (g ∘ f) x = jacobian g (f x) * jacobian f x := by
  unfold jacobian
  rw [fderiv_comp x hg hf]
  exact LinearMap.det_comp _ _

@[simp]
theorem jacobian_id (x : E) : jacobian id x = 1 := by
  unfold jacobian
  rw [fderiv_id]
  exact LinearMap.det_id

theorem jacobian_iterate {A : E → E} {p : E} (h : Differentiable ℂ A) (hp : A p = p)
    (n : ℕ) : jacobian A^[n] p = jacobian A p ^ n := by
  induction n with
  | zero => exact (jacobian_id p).trans (pow_zero _).symm
  | succ n ih =>
    rw [iterate_succ, jacobian_comp (h.iterate n _) (h _), hp, ih, pow_succ]

/-- The forward iterates take the closed unit ball arbitrarily close to zero. -/
def ShrinksUnitBall (A : E → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, MapsTo A^[n] (closedBall 0 1) (ball 0 ε)

/-- A contraction of a positive-dimensional complex vector space has Jacobian of
modulus less than one at its fixed point. -/
theorem norm_jacobian_lt_one [FiniteDimensional ℂ E] (hd : 0 < Module.finrank ℂ E)
    {A : E → E} (h : Differentiable ℂ A) (h0 : A 0 = 0) (hA : ShrinksUnitBall A) :
    ‖jacobian A 0‖ < 1 := by
  have hdet : {L : E →L[ℂ] E | ‖L.det‖ < 1} ∈ 𝓝 0 := by
    apply (isOpen_lt ContinuousLinearMap.continuous_det.norm continuous_const).mem_nhds
    change ‖LinearMap.det (0 : E →ₗ[ℂ] E)‖ < 1
    simp [hd.ne']
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hdet
  obtain ⟨n, hn⟩ := hA ε hε
  have hmap : MapsTo A^[n] (ball 0 1) (closedBall (A^[n] 0) ε) := by
    rw [iterate_fixed h0]
    exact hn.mono ball_subset_closedBall ball_subset_closedBall
  have hb := Complex.norm_fderiv_le_div_of_mapsTo_ball
    (h.iterate n).differentiableOn hmap one_pos
  rw [div_one] at hb
  have hj : ‖jacobian A^[n] 0‖ < 1 := hsub (mem_closedBall_zero_iff.mpr hb)
  rw [jacobian_iterate h h0, norm_pow] at hj
  exact lt_of_not_ge fun hge ↦ hj.not_ge (one_le_pow₀ hge)

theorem jacobian_ne_zero {e : E ≃ E} (he : Differentiable ℂ e)
    (he' : Differentiable ℂ e.symm) (x : E) : jacobian e x ≠ 0 := by
  have h := jacobian_comp (he' (e x)) (he x)
  rw [e.symm_comp_self, jacobian_id] at h
  exact right_ne_zero_of_mul_eq_one h.symm

/-- A conjugacy of the punctured covers, up to inversion, matches the *forward*
generators. The determinant is intrinsic, even before taking absolute values. -/
theorem jacobian_eq_of_punctured_conjugacy [FiniteDimensional ℂ E]
    (hd : 2 ≤ Module.finrank ℂ E) {A B f g : E → E}
    (hA : Differentiable ℂ A) (hA0 : A 0 = 0) (hAm : MapsTo A {0}ᶜ {0}ᶜ)
    (hAc : ShrinksUnitBall A) (hB : Differentiable ℂ B) (hB0 : B 0 = 0)
    (hBc : ShrinksUnitBall B)
    (hf : DifferentiableOn ℂ f {0}ᶜ) (hg : DifferentiableOn ℂ g {0}ᶜ)
    (hmf : MapsTo f {0}ᶜ {0}ᶜ) (hmg : MapsTo g {0}ᶜ {0}ᶜ)
    (hinv : InvOn g f {0}ᶜ {0}ᶜ)
    (hconj : EqOn (f ∘ A) (B ∘ f) {0}ᶜ ∨ EqOn (B ∘ f ∘ A) f {0}ᶜ) :
    EqOn (f ∘ A) (B ∘ f) {0}ᶜ ∧ jacobian A 0 = jacobian B 0 := by
  have hd' := lt_of_lt_of_le (show 0 < 2 from by decide) hd
  have := Module.nontrivial_of_finrank_pos hd'
  obtain ⟨e, ⟨he, he', he0, hef, -⟩, -⟩ :=
    existsUnique_biholomorph_of_punctured hd hd hf hg hmf hmg hinv
  have hne := jacobian_ne_zero he he' 0
  have heA : EqOn (e ∘ A) (f ∘ A) {0}ᶜ := fun _ hx ↦ hef (hAm hx)
  have hdense := dense_compl_singleton (0 : E)
  rcases hconj with hpos | hneg
  · have hc : EqOn (e ∘ A) (B ∘ e) {0}ᶜ :=
      fun _ hx ↦ (heA hx).trans ((hpos hx).trans (congrArg B (hef hx).symm))
    have hall : e ∘ A = B ∘ e := funext fun x ↦ hc.closure
      (he.comp hA).continuous (hB.comp he).continuous (hdense x)
    have hj := congrArg (fun k : E → E ↦ jacobian k 0) hall
    rw [jacobian_comp (he _) (hA _), jacobian_comp (hB _) (he _), hA0, he0,
      mul_comm (jacobian B 0)] at hj
    exact ⟨hpos, mul_left_cancel₀ hne hj⟩
  · have hc : EqOn (B ∘ e ∘ A) e {0}ᶜ :=
      fun _ hx ↦ (congrArg B (heA hx)).trans ((hneg hx).trans (hef hx).symm)
    have hall : B ∘ e ∘ A = e := funext fun x ↦ hc.closure
      (hB.comp (he.comp hA)).continuous he.continuous (hdense x)
    have hj := congrArg (fun k : E → E ↦ jacobian k 0) hall
    rw [jacobian_comp (hB _) (he.comp hA _), jacobian_comp (he _) (hA _),
      comp_apply, hA0, he0, mul_comm (jacobian e 0), ← mul_assoc] at hj
    have hp : jacobian B 0 * jacobian A 0 = 1 :=
      mul_right_cancel₀ hne (hj.trans (one_mul _).symm)
    have hlt := (mul_le_of_le_one_left (norm_nonneg (jacobian A 0))
      (norm_jacobian_lt_one hd' hB hB0 hBc).le).trans_lt (norm_jacobian_lt_one hd' hA hA0 hAc)
    rw [← norm_mul, hp, norm_one] at hlt
    exact (lt_irrefl _ hlt).elim

end ComplexGeometry
