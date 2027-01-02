module

public import ComplexGeometry.Curve.Germ.CurveDivisibility
public import Mathlib.Topology.LocallyFinsupp
public import ComplexGeometry.Curve.Germ.VanishingOrder
public import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.Curve.Germ.VanishingOrderMap
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar

/-!
# Zero divisors of holomorphic sections on curves

Use locally finite integer functions with positive multiplicities for zeros.
A section with dense nonzero locus has finite order everywhere. A nonzero
section on a preconnected curve has dense nonzero locus. On a compact curve
the support is finite.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]

namespace LineCocycle

variable {ι κ : Type*} (L : LineCocycle ℂ B ι) {K : LineCocycle ℂ B κ}
  {b : B} {s : L.sections}

omit [IsManifold 𝓘(ℂ) ∞ B] in
/-- A section with dense nonzero locus has finite vanishing order at every point. -/
theorem vanishingOrder_ne_top_of_dense (hs : Dense {x | s.val x ≠ 0}) (b : B) :
    L.vanishingOrder s b ≠ ⊤ := by
  intro h
  have hz := (L.vanishingOrder_eq_top s).mp h
  obtain ⟨z, hn, hz⟩ := ((mem_closure_iff_frequently.mp (hs b)).and_eventually hz).exists
  exact hn hz

/-- A section with dense nonzero locus is nonzero in a punctured neighborhood of each point. -/
theorem eventually_ne_zero_of_dense (hs : Dense {x | s.val x ≠ 0}) (b : B) :
    ∀ᶠ z in 𝓝[≠] b, s.val z ≠ 0 := by
  have ha := (L.mem_sections_iff_at_index.mp s.property) b
  have hn : curveOrderAt (L.coeff s.val (L.indexAt b)) b ≠ ⊤ :=
    L.vanishingOrder_ne_top_of_dense hs b
  have he := eventually_ne_zero_of_curveOrderAt_ne_top ha hn
  have hdom : ∀ᶠ z in 𝓝 b, z ∈ L.domain (L.indexAt b) :=
    (L.domain (L.indexAt b)).isOpen.mem_nhds (L.mem_domain b)
  filter_upwards [he, hdom.filter_mono nhdsWithin_le_nhds] with z hz hzd
  exact (L.coeff_eq_zero_iff s.val hzd).not.mp hz

/-- The locally finite divisor of a section whose nonzero locus is dense. -/
@[expose] def zeroDivisorOfDense (s : L.sections) (hs : Dense {x | s.val x ≠ 0}) :
    Function.locallyFinsupp B ℤ where
  toFun b := (L.vanishingOrder s b).toNat
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' := by
    intro b _
    have h := eventually_nhdsWithin_iff.mp (L.eventually_ne_zero_of_dense hs b)
    refine ⟨{z | z ≠ b → s.val z ≠ 0}, h, ?_⟩
    apply (finite_singleton b).subset
    rintro z ⟨hz, hsupport⟩
    by_contra hn
    have hv := (L.vanishingOrder_eq_zero s).mpr (hz hn)
    apply hsupport
    simp [hv]

/-- The coefficient of the zero divisor is the section's vanishing order. -/
theorem zeroDivisorOfDense_apply (hs : Dense {x | s.val x ≠ 0}) (b : B) :
    L.zeroDivisorOfDense s hs b = ((L.vanishingOrder s b).toNat : ℤ) := by rfl

/-- A zero divisor has nonnegative coefficients. -/
theorem zeroDivisorOfDense_nonneg (hs : Dense {x | s.val x ≠ 0}) :
    0 ≤ L.zeroDivisorOfDense s hs := by
  intro b
  change (0 : ℤ) ≤ ((L.vanishingOrder s b).toNat : ℤ)
  exact Int.natCast_nonneg _

/-- Comparing dense-section zero divisors is equivalent to comparing their vanishing orders. -/
theorem zeroDivisorOfDense_le_iff {t : K.sections} (hs : Dense {x | s.val x ≠ 0})
    (ht : Dense {x | t.val x ≠ 0}) :
    L.zeroDivisorOfDense s hs ≤ K.zeroDivisorOfDense t ht ↔
      ∀ b, L.vanishingOrder s b ≤ K.vanishingOrder t b := by
  change (∀ b, ((L.vanishingOrder s b).toNat : ℤ) ≤ ((K.vanishingOrder t b).toNat : ℤ)) ↔ _
  constructor
  · intro h b
    have hn : (L.vanishingOrder s b).toNat ≤ (K.vanishingOrder t b).toNat := by
      exact_mod_cast h b
    have h' := ENat.natCast_le_natCast.mpr hn
    simpa only [ENat.natCast_toNat (L.vanishingOrder_ne_top_of_dense hs b),
      ENat.natCast_toNat (K.vanishingOrder_ne_top_of_dense ht b)] using h'
  · intro h b
    have hn := ENat.toNat_le_toNat (h b) (K.vanishingOrder_ne_top_of_dense ht b)
    exact_mod_cast hn

variable [PreconnectedSpace B]

/-- A nonzero section on a preconnected curve is nonzero near each point away from it. -/
theorem eventually_ne_zero (hs : s ≠ 0) (b : B) : ∀ᶠ z in 𝓝[≠] b, s.val z ≠ 0 :=
  L.eventually_ne_zero_of_dense (L.dense_nonzero hs) b

/-- Positive multiplicity at zeros. The zero section is excluded. -/
@[expose] def zeroDivisor (s : L.sections) (hs : s ≠ 0) : Function.locallyFinsupp B ℤ :=
  L.zeroDivisorOfDense s (L.dense_nonzero hs)

/-- The dense and nonzero-section constructions agree on a preconnected curve. -/
theorem zeroDivisorOfDense_eq_zeroDivisor (hs : s ≠ 0) (hd : Dense {x | s.val x ≠ 0}) :
    L.zeroDivisorOfDense s hd = L.zeroDivisor s hs := by rfl

/-- The coefficient of the divisor of a nonzero section is its vanishing order. -/
theorem zeroDivisor_apply (hs : s ≠ 0) (b : B) :
    L.zeroDivisor s hs b = ((L.vanishingOrder s b).toNat : ℤ) := by
  rfl

/-- The divisor of a nonzero section is effective. -/
theorem zeroDivisor_nonneg (hs : s ≠ 0) : 0 ≤ L.zeroDivisor s hs :=
  L.zeroDivisorOfDense_nonneg (L.dense_nonzero hs)

theorem support_zeroDivisor (hs : s ≠ 0) :
    Function.support (L.zeroDivisor s hs) = {b | s.val b = 0} := by
  ext b
  change ((L.vanishingOrder s b).toNat : ℤ) ≠ 0 ↔ s.val b = 0
  simp [ENat.toNat_eq_zero, L.vanishingOrder_ne_top hs b, L.vanishingOrder_eq_zero]

theorem finite_zeroSet [T2Space B] [CompactSpace B] (hs : s ≠ 0) :
    {b | s.val b = 0}.Finite := by
  rw [← L.support_zeroDivisor hs]
  exact (L.zeroDivisor s hs).finite_support

theorem zeroDivisor_le_iff {t : K.sections} (hs : s ≠ 0) (ht : t ≠ 0) :
    L.zeroDivisor s hs ≤ K.zeroDivisor t ht ↔
      ∀ b, L.vanishingOrder s b ≤ K.vanishingOrder t b := by
  exact L.zeroDivisorOfDense_le_iff (L.dense_nonzero hs) (K.dense_nonzero ht)

end LineCocycle

end ComplexGeometry
