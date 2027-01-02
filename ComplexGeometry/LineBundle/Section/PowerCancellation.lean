module

import ComplexGeometry.LineBundle.Chern.TorsionHomology
public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Canceling a common power of line bundles

The difference class has order dividing the exponent. Monodromy
identifies a cyclic quotient of first integral homology of this order.
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {n : ℕ}

/-- The Hom line measures the obstruction to canceling the power. -/
theorem isTrivial_power_homLine_iff :
    ((L.homLine K).power n).IsTrivial ↔ Nonempty ((L.power n).Iso (K.power n)) := by
  rw [← picardClass_eq_one_iff, picardClass_power, homLine, picardClass_tensor,
    picardClass_dual, zpow_natCast, mul_pow, inv_pow, inv_mul_eq_one]
  simpa only [picardClass_power, zpow_natCast] using
    (picardClass_eq_iff (L.power n) (K.power n))

variable [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [ConnectedSpace M]

/-- Coprimality with the cardinal of first homology suffices. -/
theorem nonempty_iso_of_power_of_coprime (hn : 0 < n)
    (hc : n.Coprime (Nat.card (FirstHomology M)))
    (e : (L.power n).Iso (K.power n)) : Nonempty (L.Iso K) := by
  have ht : (L.homLine K).IsTorsion := ⟨n, hn, isTrivial_power_homLine_iff.mpr ⟨e⟩⟩
  have hd : orderOf (L.homLine K).picardClass ∣ n :=
    ((L.homLine K).isTrivial_natPower_iff n).mp (isTrivial_power_homLine_iff.mpr ⟨e⟩)
  have he : orderOf (L.homLine K).picardClass = 1 :=
    Nat.eq_one_of_dvd_coprimes hc hd ht.orderOf_dvd_card_firstHomology
  have htriv : (L.homLine K).IsTrivial := (L.homLine K).isTrivial_iff_orderOf_eq_one.mpr he
  apply (picardClass_eq_iff L K).mp
  have hh := (picardClass_eq_one_iff (L.homLine K)).mpr htriv
  rw [homLine, picardClass_tensor, picardClass_dual, inv_mul_eq_one] at hh
  exact hh

/-- Integral first homology zero allows every positive exponent. -/
theorem nonempty_iso_of_power [Subsingleton (FirstHomology M)] (hn : 0 < n)
    (e : (L.power n).Iso (K.power n)) : Nonempty (L.Iso K) := by
  have ht : (L.homLine K).IsTorsion := ⟨n, hn, isTrivial_power_homLine_iff.mpr ⟨e⟩⟩
  have htriv := ht.isTrivial_of_subsingleton_firstHomology
  apply (picardClass_eq_iff L K).mp
  have hh := (picardClass_eq_one_iff (L.homLine K)).mpr htriv
  rw [homLine, picardClass_tensor, picardClass_dual, inv_mul_eq_one] at hh
  exact hh

end ComplexGeometry.LineCocycle
