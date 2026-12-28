module

public import ANNS.ChapterI.LineCommon
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Local holomorphic lifts of the normalized exponential

Use the period of the exponential sequence and keep the chosen continuous
lift. Differences of two such lifts need not use a common branch cut.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open ANNS.LineClass

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {V : Set M} {f g : M → ℂ}

/-- A continuous lift through the normalized exponential is holomorphic
wherever its exponential is holomorphic. -/
theorem contMDiffAt_of_exp {x : M} (hc : ContinuousAt g x)
    (he : (fun y ↦ (Exp (g y)).val) =ᶠ[𝓝 x] f) (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g x := by
  have hx : f x ≠ 0 := by
    rw [← he.self_of_nhds]
    exact Complex.exp_ne_zero _
  have hc' : ContinuousAt (fun y ↦ ((g y - g x) * period).im) x := by
    exact Complex.continuous_im.continuousAt.comp ((hc.sub continuousAt_const).mul continuousAt_const)
  have hs : ∀ᶠ y in 𝓝 x, -Real.pi < ((g y - g x) * period).im ∧
      ((g y - g x) * period).im < Real.pi := by
    have hn : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (((g x - g x) * period).im) := by
      simpa using (Ioo_mem_nhds (a := -Real.pi) (b := Real.pi) (x := 0) (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
    exact hc'.eventually hn
  have hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
      (fun y ↦ g x + Complex.log (f y / f x) / period) x := by
    have hlog : ContDiffAt ℂ ∞ Complex.log (f x / f x) :=
      Complex.contDiffAt_log (by simp [div_self hx])
    have hi : ContDiffAt ℂ ∞ (fun z : ℂ ↦ z / f x) (f x) := contDiffAt_id.div_const _
    have hhlog : ContDiffAt ℂ ∞ (fun z : ℂ ↦ Complex.log (z / f x)) (f x) := hlog.comp (f := fun z : ℂ ↦ z / f x) (f x) hi
    have hout : ContDiffAt ℂ ∞ (fun z : ℂ ↦ g x + Complex.log (z / f x) / period) (f x) :=
      contDiffAt_const.add (hhlog.div_const period)
    exact hout.contMDiffAt.comp x hf
  apply hh.congr_of_eventuallyEq
  filter_upwards [hs, he] with y hy heq
  have heqx := he.self_of_nhds
  have hratio : f y / f x = Complex.exp ((g y - g x) * period) := by
    rw [← heq, ← heqx]
    simp [Exp, sub_mul, Complex.exp_sub]
  rw [hratio, Complex.log_exp hy.1 (le_of_lt hy.2), mul_div_cancel_right₀ _ period_ne]
  ring

theorem contMDiffOn_of_exp (hV : IsOpen V) (hc : ContinuousOn g V)
    (he : ∀ y ∈ V, (Exp (g y)).val = f y) (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g V := by
  intro x hx
  exact (contMDiffAt_of_exp (hc.continuousAt (hV.mem_nhds hx))
    (by filter_upwards [hV.mem_nhds hx] with y hy; exact he y hy)
    ((hf x hx).contMDiffAt (hV.mem_nhds hx))).contMDiffWithinAt

theorem exists_local_exp_lift (hV : IsOpen V) (hf : ContinuousOn f V)
    (hn : ∀ y ∈ V, f y ≠ 0) {x : M} (hx : x ∈ V) :
    ∃ (U : Opens M) (g : M → ℂ), x ∈ U ∧ (U : Set M) ⊆ V ∧ ContinuousOn g U ∧
      ∀ y ∈ U, (Exp (g y)).val = f y := by
  classical
  let F : M → ℂˣ := fun y ↦ if h : f y ≠ 0 then Units.mk0 (f y) h else 1
  have hF : ∀ y ∈ V, (F y : ℂ) = f y := by
    intro y hy
    simp [F, hn y hy]
  have hFc : ContinuousOn F V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply Units.continuous_iff.mpr
    constructor
    · have h := hf.domRestrict
      convert h using 1
      funext y
      exact hF y y.property
    · have h := (hf.inv₀ hn).domRestrict
      convert h using 1
      funext y
      simp only [Units.val_inv_eq_inv_val]
      change ((F y : ℂ)⁻¹) = (f y)⁻¹
      rw [hF y y.property]
  obtain ⟨W, g, hW, hxW, hWV, hg, he⟩ := local_log hV hFc x hx
  refine ⟨⟨W, hW⟩, g, hxW, hWV, hg, ?_⟩
  intro y hy
  exact (congrArg Units.val (he y hy)).trans (hF y (hWV hy))

theorem exists_local_holomorphic_log (hV : IsOpen V) (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f V)
    (hn : ∀ y ∈ V, f y ≠ 0) {x : M} (hx : x ∈ V) :
    ∃ (U : Opens M) (g : M → ℂ), x ∈ U ∧ (U : Set M) ⊆ V ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g U ∧ ∀ y ∈ U, (Exp (g y)).val = f y := by
  obtain ⟨U, g, hxU, hUV, hg, he⟩ := exists_local_exp_lift hV hf.continuousOn hn hx
  exact ⟨U, g, hxU, hUV, contMDiffOn_of_exp U.isOpen hg he (hf.mono hUV), he⟩

end ComplexGeometry
