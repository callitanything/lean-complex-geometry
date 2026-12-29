module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card

/-!
# Regular values on the first coordinate axis
-/

public noncomputable section

open Filter Function Metric Module Set Topology
namespace ComplexGeometry

namespace SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {u : E → ℂ × ℂ} {g : ℂ → ℂ} {A : ℂ × ℂ →L[ℂ] E}

theorem slice_derivative {f : E → E} (hu : DifferentiableAt ℂ u x)
    (hi : Injective (fderiv ℂ u x)) (hg : DifferentiableAt ℂ g (u x).1)
    (hd : deriv g (u x).1 ≠ 0) (hA : Injective A)
    (hf : f =ᶠ[𝓝 x] fun t ↦ A (g (u t).1, (u t).2)) :
    DifferentiableAt ℂ f x ∧ Injective (fderiv ℂ f x) := by
  have h₁ := hg.hasDerivAt.comp_hasFDerivAt x hu.hasFDerivAt.fst
  have h₂ := h₁.prodMk hu.hasFDerivAt.snd
  have h₃ := (A.hasFDerivAt.comp x h₂).congr_of_eventuallyEq hf
  refine ⟨h₃.differentiableAt, ?_⟩
  rw [h₃.fderiv]
  intro a b h
  change A (deriv g (u x).1 * (fderiv ℂ u x a).1, (fderiv ℂ u x a).2) =
    A (deriv g (u x).1 * (fderiv ℂ u x b).1, (fderiv ℂ u x b).2) at h
  obtain ⟨h₄, h₅⟩ := Prod.mk.inj (hA h)
  exact hi (Prod.ext (mul_left_cancel₀ hd h₄) h₅)

theorem slice_bijOn {B : Set E} {f : E → E} (hu : InjOn u B) (hA : Injective A)
    (hf : ∀ t ∈ B, f t = A (g (u t).1, (u t).2)) (w : ℂ) :
    BijOn (fun t ↦ (u t).1) {t ∈ B | f t = A (w, 0)}
      {z ∈ {z | (z, 0) ∈ u '' B} | g z = w} := by
  have hprop {t : E} (ht : t ∈ B) :
      f t = A (w, 0) ↔ g (u t).1 = w ∧ (u t).2 = 0 := by
    rw [hf t ht, hA.eq_iff, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rintro t ⟨ht, he⟩
    obtain ⟨h₁, h₂⟩ := (hprop ht).mp he
    exact ⟨⟨t, ht, Prod.ext rfl h₂⟩, h₁⟩
  · rintro a ⟨ha, he⟩ b ⟨hb, he'⟩ h
    exact hu ha hb (Prod.ext h (((hprop ha).mp he).2.trans ((hprop hb).mp he').2.symm))
  · rintro z ⟨⟨t, ht, he⟩, hz⟩
    refine ⟨t, ⟨ht, (hprop ht).mpr ?_⟩, congrArg Prod.fst he⟩
    rw [he]
    exact ⟨hz, rfl⟩

end SurfaceIndex
end ComplexGeometry
