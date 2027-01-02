module

import ComplexGeometry.LineBundle.Section.Power.PowerQuotient
public import Mathlib.Data.Nat.Find
public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.Divisor.DefiningSection.Basic
import ComplexGeometry.Divisor.DefiningSection.DefiningDivision

/-!
# The largest power of a smooth hypersurface dividing a section

One holomorphic disc of finite contact through the hypersurface bounds
all possible exponents.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

theorem powSection_le_orderAlong {n : ℕ} (h : DividesSection (L.powSection s n) t)
    {c : ℂ → X} (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0) (hz : s.val (c 0) = 0) :
    (n : ℕ∞) ≤ K.orderAlong t c := by
  have ho : 1 ≤ L.orderAlong s c := Order.one_le_iff_ne_zero.mpr
    (fun he ↦ (orderAlong_eq_zero hc).mp he hz)
  have ht := h.le_orderAlong hc
  rw [orderAlong_powSection s n hc] at ht
  exact (le_mul_of_one_le_right zero_le ho).trans ht

theorem exists_maximal_dividing_power (s : L.sections) (t : K.sections)
    {c : ℂ → X} (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0) (hz : s.val (c 0) = 0)
    (ht : K.orderAlong t c ≠ ⊤) :
    ∃ n : ℕ, DividesSection (L.powSection s n) t ∧
      ∀ m : ℕ, DividesSection (L.powSection s m) t → m ≤ n := by
  classical
  let P := fun m ↦ DividesSection (L.powSection s m) t
  refine ⟨Nat.findGreatest P (K.orderAlong t c).toNat,
    Nat.findGreatest_spec (P := P) (Nat.zero_le (K.orderAlong t c).toNat) (dividesSection_powSection_zero s t),?_⟩
  intro m h
  refine Nat.le_findGreatest (P := P) ?_ h
  simpa using ENat.toNat_le_toNat (powSection_le_orderAlong h hc hz) ht

theorem IsDefiningSection.exists_quotient_of_finite_order
    [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
    {S : Set X} (h : IsDefiningSection s S)
    {c : ℂ → X} (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0) (hz : c 0 ∈ S)
    (ht : K.orderAlong t c ≠ ⊤) :
    ∃ (n : ℕ) (u : (L.power n).Hom K), u.mapSections (L.powSection s n) = t ∧
      ∃ x ∈ S, u.val x ≠ 0 := by
  obtain ⟨n,⟨u,hu⟩,hmax⟩ := exists_maximal_dividing_power s t hc ((h.zero_iff _).mpr hz) ht
  refine ⟨n,u,hu,?_⟩
  by_contra! hv
  have hs := (h.dividesSection_iff).mpr hv
  exact (Nat.not_succ_le_self n) (hmax _ (dividesSection_powSection_succ hu hs))

end LineCocycle

end ComplexGeometry
