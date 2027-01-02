module

import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormCocycle
public import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormPeriod
public import ComplexGeometry.Manifold.OneForm.Integral.OneFormPullback
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Naturality and the period obstruction to exactness
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealOneForm

universe u

variable {E F : Type*} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] {α η : RealOneForm E M} {L K : FirstHomology M →+ ℝ}

theorem IsPeriod.pullback (h : α.IsPeriod L) {f : N → M}
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f) :
    (α.pullback F f).IsPeriod (L.comp (FirstHomology.map ⟨f,hf.continuous⟩)) := by
  intro x γ
  obtain ⟨U,hU,he⟩ := h (f x) (γ.map hf.continuous)
  refine ⟨U,fun t ↦ ?_,?_⟩
  · obtain ⟨u,hu,he'⟩ := hU t
    change α.HasPrimitiveAt u (f (γ t)) at hu
    exact ⟨u ∘ f,hu.pullback (z := γ t) (f := f) (Eventually.of_forall hf),he'⟩
  · rw [AddMonoidHom.comp_apply,hurewicz_map]
    exact he

theorem IsPeriod.sub (h : α.IsPeriod L) (k : η.IsPeriod K) : (α - η).IsPeriod (L - K) := by
  have he : (-1 : ℝ) • η = -η := by
    funext x
    change (-1 : ℝ) • (η x) = -η x
    ext y
    change (-1 : ℝ) * η x y = -(η x y)
    exact neg_one_mul _
  simpa only [he,neg_one_smul,← sub_eq_add_neg] using h.add (k.smul (-1))

theorem IsPeriod.exact_sub_iff [IsManifold 𝓘(ℝ,E) ∞ M] [PathConnectedSpace M]
    (h : α.IsPeriod L) (k : η.IsPeriod K) : (α - η).Exact ↔ L = K := by
  rw [exact_iff_isPeriod_zero,← sub_eq_zero]
  exact ⟨fun e ↦ (h.sub k).unique e,fun e ↦ e ▸ h.sub k⟩

end RealOneForm

end ComplexGeometry
