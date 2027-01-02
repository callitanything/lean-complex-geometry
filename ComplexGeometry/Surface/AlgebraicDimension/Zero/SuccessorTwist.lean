module

import ComplexGeometry.Surface.Divisor.Cohomology.TwistCohomology
public import ComplexGeometry.LineBundle.Cohomology.Basic
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Vanishing in degree two around the successor power of an adjoint line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X] [T2Space X] [CompactSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {A : LineCocycle E X ν} {s : L.sections}
  (d : finrank ℂ E = 2)
  {m : ℕ} {u : (K.power m).sections} (hu : u ≠ 0) (hs : s ≠ 0)
  (hz : Subsingleton ((K.tensor L).cohomology 2))

include d hu hs hz

/-- With an effective positive multiple of K and an effective divisor L,
subtracting L from the successor power still leaves an effective twist
of K + L. In particular, one vanishing hypothesis suffices. -/
theorem subsingleton_successor_sub_divisor (hm : 0 < m) :
    Subsingleton ((L.homLine ((K.tensor L).power (↑(m + 1 : ℕ)))).cohomology 2) := by
  have ht := tensorSections_ne_zero hu (powSection_ne_zero hs (m - 1))
  apply subsingleton_cohomology_two_of_twist d (dense_nonzero ht) _ hz
  rw [homLine,picardClass_tensor,picardClass_tensor,picardClass_tensor,picardClass_dual,
    picardClass_power,picardClass_power,picardClass_power,picardClass_tensor,
    ← div_eq_inv_mul,eq_div_iff_mul_eq']
  simp only [zpow_natCast,mul_pow]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one,pow_succ]
  ac_rfl

theorem subsingleton_successor_of_effective_power (hm : 0 < m) :
    Subsingleton (((K.tensor L).power (↑(m + 1 : ℕ))).cohomology 2) := by
  have h := subsingleton_successor_sub_divisor d hu hs hz hm
  exact (surjective_twist_cohomology_two d (dense_nonzero hs)
    ((K.tensor L).power (↑(m + 1 : ℕ)))).subsingleton

end ComplexGeometry.LineCocycle
