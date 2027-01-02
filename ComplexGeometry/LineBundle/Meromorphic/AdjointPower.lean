module

import ComplexGeometry.LineBundle.Meromorphic.EffectivePower
public import ComplexGeometry.LineBundle.Picard.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import ComplexGeometry.LineBundle.Picard.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Recovering a section from an effective power and a twisted successor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {A : LineCocycle E X κ}
  {B : LineCocycle E X ν} {s : L.sections} {t : A.sections} {v : B.sections}
  (ha : algebraicDimension E X = 0)
  {m : ℕ} (hm : 0 < m) {u : (L.power m).sections} (hu : u ≠ 0)

include ha hm hu

/-- An effective twist of the next power suffices. The twist itself
can have zeros. -/
theorem exists_section_of_twisted_successor (ht : t ≠ 0) (hv : v ≠ 0)
    (he : B.picardClass = L.picardClass ^ (m + 1) * A.picardClass) :
    ∃ s : L.sections, s ≠ 0 := by
  apply exists_section_of_effective_power_difference ha (tensorSections_ne_zero hu ht) hv _ hm hu
  rw [picardClass_tensor,picardClass_power,zpow_natCast,he,pow_succ]
  ac_rfl

/-- Application with the twist given by the same power of an effective
divisor. No condition on its common components with the first section
is required. -/
theorem exists_section_of_adjoint_successor (ht : t ≠ 0)
    {w : ((L.tensor A).power ((m : ℤ) + 1)).sections} (hw : w ≠ 0) :
    ∃ s : L.sections, s ≠ 0 := by
  apply exists_section_of_twisted_successor ha hm hu (powSection_ne_zero ht (m + 1)) hw
  rw [picardClass_power,picardClass_tensor,picardClass_power,
    ← Nat.cast_succ,mul_zpow,zpow_natCast,zpow_natCast]

/-- If the original system is empty, the next twisted system stays empty. -/
theorem subsingleton_adjoint_successor (ht : t ≠ 0) (h : Subsingleton L.sections) :
    Subsingleton ((L.tensor A).power ((m : ℤ) + 1)).sections := by
  suffices ∀ w : ((L.tensor A).power ((m : ℤ) + 1)).sections, w = 0 from
    ⟨fun w z ↦ (this w).trans (this z).symm⟩
  intro w
  by_contra hw
  obtain ⟨s,hs⟩ := exists_section_of_adjoint_successor ha hm hu ht hw
  exact hs (h.elim _ _)

end ComplexGeometry.LineCocycle
