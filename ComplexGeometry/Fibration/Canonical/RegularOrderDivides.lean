module

import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Divisibility of the canonical order by a regular fiber order

The result uses restriction to a single regular fiber. It also applies
when the order of the canonical class of the total space is infinite,
represented by zero.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E F : Type*} {M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

theorem regularFiberOrder_dvd_canonicalOrder (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    (regularFiberAtlas e hp b hd).order ∣ canonicalOrder E M := by
  let C := regularFiberAtlas e hp b hd
  let : ChartedSpace F ↥(p ⁻¹' {b}) := C.chartedSpace
  let : IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b}) := C.isManifold
  have hh := orderOf_pullback_dvd C.contMDiff_val (canonicalLine E M)
  have he := (regularFiberAdjunction e hp b hd).picardClass_eq
  rw [he, orderOf_canonicalLine, orderOf_canonicalLine] at hh
  exact hh

theorem canonicalOrder_eq_mul_orderOf_power {d : ℕ} (hd : d ∣ canonicalOrder E M) :
    canonicalOrder E M = d * orderOf ((canonicalLine E M).power d).picardClass := by
  by_cases hd0 : d = 0
  · subst d
    have hz : canonicalOrder E M = 0 := by simpa using hd
    simp [hz]
  · have hdiv : d ∣ orderOf (canonicalLine E M).picardClass := by
      simpa only [orderOf_canonicalLine] using hd
    rw [picardClass_power, zpow_natCast, orderOf_pow_of_dvd hd0 hdiv,
      orderOf_canonicalLine]
    exact (Nat.mul_div_cancel' hd).symm

end ComplexGeometry.LineCocycle
