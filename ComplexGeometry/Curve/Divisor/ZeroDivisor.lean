module

public import ComplexGeometry.Curve.Germ.VanishingOrderMap
public import ComplexGeometry.Curve.Germ.CurveDivisibility
public import Mathlib.Topology.LocallyFinsupp

/-!
# The divisor of a nonzero holomorphic section on a connected curve

Use Mathlib's locally finite integer functions, with positive
multiplicities for zeros. A nonzero section on a preconnected curve
has finite order everywhere. On a compact curve the support is finite.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]

namespace LineCocycle

variable {ι κ : Type*} (L : LineCocycle ℂ B ι) {K : LineCocycle ℂ B κ}
  {b : B}
  [PreconnectedSpace B] {s : L.sections}

theorem eventually_ne_zero (hs : s ≠ 0) (b : B) : ∀ᶠ z in 𝓝[≠] b, s.val z ≠ 0 := by
  have ha := (L.mem_sections_iff_at_index.mp s.property) b
  have hn : curveOrderAt (L.coeff s.val (L.indexAt b)) b ≠ ⊤ := L.vanishingOrder_ne_top hs b
  have he := eventually_ne_zero_of_curveOrderAt_ne_top ha hn
  have hdom : ∀ᶠ z in 𝓝 b, z ∈ L.domain (L.indexAt b) :=
    (L.domain (L.indexAt b)).isOpen.mem_nhds (L.mem_domain b)
  filter_upwards [he, hdom.filter_mono nhdsWithin_le_nhds] with z hz hzd
  exact (L.coeff_eq_zero_iff s.val hzd).not.mp hz

/-- Positive multiplicity at zeros. The zero section is excluded. -/
def zeroDivisor (s : L.sections) (hs : s ≠ 0) : Function.locallyFinsupp B ℤ where
  toFun b := (L.vanishingOrder s b).toNat
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' := by
    intro b _
    have h := eventually_nhdsWithin_iff.mp (L.eventually_ne_zero hs b)
    refine ⟨{z | z ≠ b → s.val z ≠ 0}, h, ?_⟩
    apply (finite_singleton b).subset
    rintro z ⟨hz, hsupport⟩
    by_contra hn
    have hv := (L.vanishingOrder_eq_zero s).mpr (hz hn)
    apply hsupport
    simp [hv]

theorem zeroDivisor_apply (hs : s ≠ 0) (b : B) :
    L.zeroDivisor s hs b = ((L.vanishingOrder s b).toNat : ℤ) := by
  rfl

theorem zeroDivisor_nonneg (hs : s ≠ 0) : 0 ≤ L.zeroDivisor s hs := by
  intro b
  change (0 : ℤ) ≤ ((L.vanishingOrder s b).toNat : ℤ)
  exact Int.natCast_nonneg _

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
  change (∀ b, ((L.vanishingOrder s b).toNat : ℤ) ≤ ((K.vanishingOrder t b).toNat : ℤ)) ↔ _
  constructor
  · intro h b
    have hn : (L.vanishingOrder s b).toNat ≤ (K.vanishingOrder t b).toNat := by
      exact_mod_cast h b
    have h' := ENat.natCast_le_natCast.mpr hn
    simpa only [ENat.natCast_toNat (L.vanishingOrder_ne_top hs b),
      ENat.natCast_toNat (K.vanishingOrder_ne_top ht b)] using h'
  · intro h b
    have hn := ENat.toNat_le_toNat (h b) (K.vanishingOrder_ne_top ht b)
    exact_mod_cast hn

end LineCocycle

end ComplexGeometry
