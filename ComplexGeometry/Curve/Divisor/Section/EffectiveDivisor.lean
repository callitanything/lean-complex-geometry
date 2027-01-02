module

public import ComplexGeometry.Curve.Divisor.DivisorLine
public import ComplexGeometry.Curve.Divisor.ZeroDivisor

/-!
# The distinguished section of an effective divisor

In its preferred presentation the section can have discontinuous
pointwise coefficients. In a fixed frame the coefficient is exactly
the local equation, including at the center of that frame.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  (D : Function.locallyFinsupp B ℤ) {a b x : B}
  [IsManifold 𝓘(ℂ) ∞ B]
  (hD : 0 ≤ D)

/-- Stored scalar of the section represented by the constant meromorphic function one. -/
@[expose] def distinguished (x : B) : ℂ := if D x = 0 then 1 else 0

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
@[expose] def canonicalSection (hD : 0 ≤ D) : (line D).sections := by
  let : T1Space B := ChartedSpace.t1Space ℂ B
  exact ⟨distinguished D, by
    apply (line D).mem_sections_iff_at_index.mpr
    intro x
    apply ((contMDiffAt_curveParameter x).pow (D x).toNat).congr_of_eventuallyEq
    filter_upwards [((domain D x).isOpen.mem_nhds (mem_domain D x))] with y hy
    exact coeff_distinguished D hD hy
  ⟩

/-- The preferred-frame value is one off the divisor support and zero on it. -/
theorem canonicalSection_apply (x : B) :
    (canonicalSection D hD).val x = if D x = 0 then 1 else 0 := by
  rfl

/-- The vanishing order of the canonical section is the prescribed multiplicity. -/
theorem vanishingOrder_canonicalSection (b : B) :
    (line D).vanishingOrder (canonicalSection D hD) b = ((D b).toNat : ℕ∞) := by
  let : T1Space B := ChartedSpace.t1Space ℂ B
  change curveOrderAt ((line D).coeff (canonicalSection D hD).val b) b = _
  have he : (line D).coeff (canonicalSection D hD).val b =ᶠ[𝓝 b]
      fun x ↦ curveParameter b x ^ (D b).toNat := by
    filter_upwards [((domain D b).isOpen.mem_nhds (mem_domain D b))] with x hx
    exact coeff_distinguished D hD hx
  rw [curveOrderAt_congr he, curveOrderAt_pow (contMDiffAt_curveParameter b),
    curveOrderAt_curveParameter, mul_one]

/-- The canonical section has dense nonzero locus, also on an empty or disconnected curve. -/
theorem canonicalSection_dense_ne_zero : Dense {x | (canonicalSection D hD).val x ≠ 0} := by
  intro b
  apply mem_closure_iff_frequently.mpr
  by_contra hn
  have hz : ∀ᶠ z in 𝓝 b, (canonicalSection D hD).val z = 0 := by
    have hn' := not_frequently.mp hn
    filter_upwards [hn'] with z hz
    exact not_ne_iff.mp hz
  have ht := ((line D).vanishingOrder_eq_top (canonicalSection D hD)).mpr hz
  rw [vanishingOrder_canonicalSection] at ht
  exact ENat.natCast_ne_top _ ht

/-- The zero divisor formed using dense nonvanishing recovers the effective divisor. -/
theorem zeroDivisorOfDense_canonicalSection :
    (line D).zeroDivisorOfDense (canonicalSection D hD) (canonicalSection_dense_ne_zero D hD) = D := by
  ext b
  rw [LineCocycle.zeroDivisorOfDense_apply, vanishingOrder_canonicalSection]
  simp only [ENat.toNat_natCast]
  exact Int.toNat_of_nonneg (hD b)

/-- On a nonempty curve the canonical section is not the zero section. -/
theorem canonicalSection_ne_zero [Nonempty B] : canonicalSection D hD ≠ 0 := by
  obtain ⟨b⟩ := ‹Nonempty B›
  intro h
  have htop : (line D).vanishingOrder (canonicalSection D hD) b = ⊤ := by
    apply ((line D).vanishingOrder_eq_top _).mpr
    filter_upwards [] with x
    exact congrFun (congrArg Subtype.val h) x
  rw [vanishingOrder_canonicalSection D hD b] at htop
  exact ENat.natCast_ne_top _ htop

/-- On a connected curve the zero divisor of the canonical section is the divisor. -/
theorem zeroDivisor_canonicalSection [ConnectedSpace B] :
    (line D).zeroDivisor (canonicalSection D hD) (canonicalSection_ne_zero D hD) = D := by
  exact zeroDivisorOfDense_canonicalSection D hD

end ComplexGeometry.CurveDivisor
