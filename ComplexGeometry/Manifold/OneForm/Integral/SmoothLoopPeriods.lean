module

import ComplexGeometry.Manifold.OneForm.Integral.Path
import ComplexGeometry.Manifold.OneForm.Integral.SmoothRepresentative
public import ComplexGeometry.Manifold.OneForm.Cohomology.ClosedOneForm
public import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormPeriod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormCocycle

/-!
# Testing real periods by smooth loops

Every integral class is represented by a single smooth loop based at
any prescribed point. In particular, smooth loop integrals detect
exactness of a closed real one-form.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealOneForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {α η : RealOneForm E M}
  {u v : M → ℝ}

variable [IsManifold 𝓘(ℝ,E) ∞ M] [ConnectedSpace M]

theorem IsPeriod.exists_smooth_integral {L : FirstHomology M →+ ℝ} (h : α.IsPeriod L)
    (x : M) (a : FirstHomology M) :
    ∃ f : ℝ → M, ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ f ∧ (∀ t ≤ 0, f t = x) ∧
      (∀ t ≥ 1, f t = x) ∧ (∫ t in (0 : ℝ)..1, α.coeff f t 1) = L a := by
  obtain ⟨γ,f,ha,hf,he,hx,hy⟩ := exists_smooth_hurewicz E x a
  refine ⟨f,hf,hx,hy,?_⟩
  rw [← ha]
  exact h.integral_eq γ he (fun _ _ ↦ Eventually.of_forall hf)

theorem Closed.exists_positive_integral (h : α.Closed) (hn : ¬ α.Exact) (x : M) :
    ∃ f : ℝ → M, ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ f ∧ (∀ t ≤ 0, f t = x) ∧
      (∀ t ≥ 1, f t = x) ∧ 0 < ∫ t in (0 : ℝ)..1, α.coeff f t 1 := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨L,hL,-⟩ := h.existsUnique_period
  have hpos : ∃ a, 0 < L a := by
    by_contra! hle
    have hz : L = 0 := by
      ext a
      exact le_antisymm (hle a) (neg_nonpos.mp (by rw [← map_neg]; exact hle _))
    exact hn (exact_iff_isPeriod_zero.mpr (hz ▸ hL))
  obtain ⟨a,ha⟩ := hpos
  obtain ⟨f,hf,hx,hy,he⟩ := hL.exists_smooth_integral x a
  exact ⟨f,hf,hx,hy,ha.trans_eq he.symm⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] [ConnectedSpace M] in
theorem Exact.integral_eq_zero (h : α.Exact) {f : ℝ → M}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ f) (he : f 0 = f 1) :
    (∫ t in (0 : ℝ)..1, α.coeff f t 1) = 0 := by
  let γ : Path (f 0) (f 0) :=
    { toFun := fun t ↦ f t
      continuous_toFun := hf.continuous.comp continuous_subtypeVal
      source' := rfl
      target' := he.symm }
  exact h.isPeriod_zero.integral_eq γ (f := f) (fun _ ↦ rfl) (fun _ _ ↦ Eventually.of_forall hf)

theorem Closed.exact_iff_integral_eq_zero (h : α.Closed) (x : M) :
    α.Exact ↔ ∀ f : ℝ → M, ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ f → f 0 = x → f 1 = x →
      (∫ t in (0 : ℝ)..1, α.coeff f t 1) = 0 := by
  refine ⟨fun he _ hf h₀ h₁ ↦ he.integral_eq_zero hf (h₀.trans h₁.symm),fun hz ↦ ?_⟩
  by_contra hn
  obtain ⟨f,hf,hx,hy,hh⟩ := h.exists_positive_integral hn x
  exact hh.ne' (hz f hf (hx _ le_rfl) (hy _ le_rfl))

end RealOneForm

end ComplexGeometry
