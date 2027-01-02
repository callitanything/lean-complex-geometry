module

import ComplexGeometry.Manifold.Immersion.SurjectiveGerms
import ComplexGeometry.AnalyticSet.Regular.SimpleEquation
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Curve.Normalization.LocalDefect
import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Surface.Normalization.DeltaInvariant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-! # Ramification at a one-branch defect-one point -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] [T2Space B]
  {S : Set X} {i : B → X}

namespace IsCurveNormalization

/-- At a defect-one point with one branch the normalization is ramified. -/
theorem mfderiv_eq_zero_of_one_branch (h : IsCurveNormalization E S i)
    (d : finrank ℂ E = 2) (ha : IsAnalyticHypersurface E S)
    (x : X) (hd : h.delta x = 1) (hc : Nat.card ↥(i ⁻¹' {x}) = 1)
    (b : B) (hb : i b = x) : mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b = 0 := by
  classical
  have hlinear : modelDifferential ℂ E i b = 0 := by
    let D : ℂ →ₗ[ℂ] E := modelDifferential ℂ E i b
    have hsub : Subsingleton ↥(i ⁻¹' {x}) := (Nat.card_eq_one_iff_unique.mp hc).1
    let : FiniteDimensional ℂ (h.defect x) := h.finiteDimensional_defect d ha x
    by_contra hn
    have hn' : D ≠ 0 := hn
    have hinj : Injective D := LinearMap.injective_of_ne_zero hn'
    have hs : Surjective (fiberPullback h.holomorphic x) := by
      apply (surjective_fiberPullback_iff h.holomorphic x).mpr
      refine ⟨hsub,?_⟩
      intro c hc'
      have he : c = b := congrArg Subtype.val
        (hsub.elim (⟨c,hc'⟩ : ↥(i ⁻¹' {x})) ⟨b,hb⟩)
      subst c
      exact hinj
    have hss : Subsingleton (h.defect x) := (subsingleton_fiberQuotient_iff h.holomorphic).mpr hs
    have hz : h.delta x = 0 := finrank_zero_iff.mpr hss
    omega

  apply ContinuousLinearMap.ext
  intro z
  exact DFunLike.congr_fun hlinear z

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [T2Space B] in
/-- A function vanishing at a ramification point pulls back with order at least two. -/
theorem pullback_parameter_square_dvd (h : IsCurveNormalization E S i)
    (b : B) (hz : mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b = 0)
    {f : X → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f (i b)) (hf0 : f (i b) = 0) :
    ∃ g : B → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b ∧
      ∀ᶠ z in 𝓝 b, f (i z) = curveParameter b z ^ 2 * g z := by
  have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (f ∘ i) b := hf.comp b (h.holomorphic b)
  have hg0 : (f ∘ i) b = 0 := hf0
  have hder : mfderiv 𝓘(ℂ) 𝓘(ℂ) (f ∘ i) b = 0 := by
    rw [mfderiv_comp b (hf.mdifferentiableAt (by simp))
      ((h.holomorphic b).mdifferentiableAt (by simp)),hz]
    simp
  have h0 : curveOrderAt (f ∘ i) b ≠ 0 := fun he ↦ (curveOrderAt_eq_zero hg).mp he hg0
  have h1 : curveOrderAt (f ∘ i) b ≠ 1 := by
    intro he
    have hs := (curveOrderAt_eq_one_iff_surjective hg hg0).mp he
    change Surjective (modelDifferential ℂ ℂ (f ∘ i) b) at hs
    have hzD : modelDifferential ℂ ℂ (f ∘ i) b = 0 := by
      unfold modelDifferential
      rw [hder]
      rfl
    obtain ⟨z,hz'⟩ := hs 1
    simp [hzD] at hz'
  have horder : (2 : ℕ∞) ≤ curveOrderAt (f ∘ i) b := by
    by_contra! hlt
    exact h1 (le_antisymm (ENat.lt_two_iff.mp hlt) (Order.one_le_iff_ne_zero.mpr h0))
  exact (natCast_le_curveOrderAt hg).mp horder

end IsCurveNormalization
end ComplexGeometry
