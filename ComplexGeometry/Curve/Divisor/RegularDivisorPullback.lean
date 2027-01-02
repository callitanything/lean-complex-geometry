module

import ComplexGeometry.Fibration.DirectImage.Frame.RegularFrameRatio
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorPullbackFrame
public import ComplexGeometry.Curve.Divisor.Section.EffectiveDivisor
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber

/-!
# Pullback of an effective divisor with one regular point per marked fiber

Here the ratios and their proportionality follow from the divisor.
The map needs no regularity condition away from the marked fibers
apart from holomorphicity.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B M E F : Type*}
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {b : B} {U : Opens B} {x : M}

namespace CurveDivisor

open LineCocycle

variable [T1Space B] (D : Function.locallyFinsupp B ℤ) (hD : 0 ≤ D)
  (hreg : ∀ b, D b ≠ 0 → ∃ x, p x = b ∧ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

include e hreg

theorem hasProportionalFiberAt_pullback (b : B) :
    HasProportionalFiberAt hp ((line D).pullbackSections hp (canonicalSection D hD)) b
      (D b : ℚ) := by
  by_cases hb : D b = 0
  · left
    refine ⟨by simp [hb], ?_⟩
    intro x hx
    simp [pullbackSections_apply, canonicalSection_apply, hx, hb]
  · obtain ⟨x, hx, hdx⟩ := hreg b hb
    let U := domain D b
    have hbU : b ∈ U := mem_domain D b
    have hchart : (U : Set B) ⊆ (chartAt ℂ b).source := fun _ hz ↦ hz.1
    obtain ⟨t, ht, htval⟩ := exists_singleParameter_on hbU hchart
    obtain ⟨w, hw, he⟩ := exists_pullback_frame hp D hD (U := U) le_rfl htval
    have hh := hasProportionalFiberAt_of_frame_power e hp hbU hchart hx hdx htval hw
      (D b).toNat he
    have hd : ((D b).toNat : ℤ) = D b := Int.toNat_of_nonneg (hD b)
    have hdq : ((D b).toNat : ℚ) = (D b : ℚ) := by exact_mod_cast hd
    rw [← hdq]
    exact hh

theorem hasFiberRatioAt_pullback (b : B) :
    HasFiberRatioAt hp ((line D).pullbackSections hp (canonicalSection D hD)) b
      (D b : ℚ) := by
  exact (hasProportionalFiberAt_pullback e hp D hD hreg b).hasFiberRatioAt

end CurveDivisor

end ComplexGeometry
