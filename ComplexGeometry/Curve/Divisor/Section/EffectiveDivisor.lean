module

public import ComplexGeometry.Curve.Divisor.DivisorLine
public import ComplexGeometry.Curve.Divisor.ZeroDivisor

/-!
# The distinguished section of an effective divisor

In its preferred presentation the section can have discontinuous
pointwise coefficients. In a fixed frame the coefficient is exactly
the local equation, including at the center of that frame.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [T1Space B]
  (D : Function.locallyFinsupp B ℤ) {a b x : B}
  [IsManifold 𝓘(ℂ) ∞ B]
  (hD : 0 ≤ D)

/-- Stored scalar of the section represented by the constant meromorphic function one. -/
def distinguished (x : B) : ℂ := if D x = 0 then 1 else 0

include hD in
theorem coeff_distinguished (hx : x ∈ domain D a) :
    (line D).coeff (distinguished D) a x = curveParameter a x ^ (D a).toNat := by
  by_cases hxa : x = a
  · subst x
    by_cases hz : D a = 0
    · rw [coeff_of_eq_zero D _ hx hz]
      simp [distinguished, hz]
    · have hp : (D a).toNat ≠ 0 := by
        intro h
        have hh := Int.toNat_of_nonneg (hD a)
        rw [h] at hh
        exact hz hh.symm
      simp [LineCocycle.coeff, line, factor, distinguished, hz, hp]
  · rw [coeff_of_ne D _ hx hxa]
    have hx0 : D x = 0 := eq_zero_of_mem_domain D hx hxa
    have ha : ((D a).toNat : ℤ) = D a := Int.toNat_of_nonneg (hD a)
    simp only [distinguished, hx0, ↓reduceIte, mul_one, equation]
    conv_lhs => rw [← ha, zpow_natCast]

/-- Holomorphic section with precisely the prescribed divisor. -/
def canonicalSection (hD : 0 ≤ D) : (line D).sections :=
  ⟨distinguished D, by
    apply (line D).mem_sections_iff_at_index.mpr
    intro x
    apply ((contMDiffAt_curveParameter x).pow (D x).toNat).congr_of_eventuallyEq
    filter_upwards [((domain D x).isOpen.mem_nhds (mem_domain D x))] with y hy
    exact coeff_distinguished D hD hy
  ⟩

theorem canonicalSection_apply (x : B) :
    (canonicalSection D hD).val x = if D x = 0 then 1 else 0 := by
  rfl

theorem vanishingOrder_canonicalSection (b : B) :
    (line D).vanishingOrder (canonicalSection D hD) b = ((D b).toNat : ℕ∞) := by
  change curveOrderAt ((line D).coeff (canonicalSection D hD).val b) b = _
  have he : (line D).coeff (canonicalSection D hD).val b =ᶠ[𝓝 b]
      fun x ↦ curveParameter b x ^ (D b).toNat := by
    filter_upwards [((domain D b).isOpen.mem_nhds (mem_domain D b))] with x hx
    exact coeff_distinguished D hD hx
  rw [curveOrderAt_congr he, curveOrderAt_pow (contMDiffAt_curveParameter b),
    curveOrderAt_curveParameter, mul_one]

theorem canonicalSection_ne_zero [Nonempty B] : canonicalSection D hD ≠ 0 := by
  obtain ⟨b⟩ := ‹Nonempty B›
  intro h
  have htop : (line D).vanishingOrder (canonicalSection D hD) b = ⊤ := by
    apply ((line D).vanishingOrder_eq_top _).mpr
    filter_upwards [] with x
    exact congrFun (congrArg Subtype.val h) x
  rw [vanishingOrder_canonicalSection D hD b] at htop
  exact ENat.natCast_ne_top _ htop

theorem zeroDivisor_canonicalSection [ConnectedSpace B] :
    (line D).zeroDivisor (canonicalSection D hD) (canonicalSection_ne_zero D hD) = D := by
  ext b
  rw [LineCocycle.zeroDivisor_apply, vanishingOrder_canonicalSection]
  simp only [ENat.toNat_natCast]
  exact Int.toNat_of_nonneg (hD b)

end ComplexGeometry.CurveDivisor
