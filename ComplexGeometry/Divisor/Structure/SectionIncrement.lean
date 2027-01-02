module

import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorFrameAlong
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Sheaf.Cohomology.Basic
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic

/-!
# Section increments controlled by a divisor, including all its multiplicities
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory Module

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {s t : L.sections}

/-- The target retains all multiplicities of the divisor of zeros. -/
theorem finrank_sections_le_add_divisor {κ : Type*} (K : LineCocycle E M κ)
    (hs : Dense {x | s.val x ≠ 0}) :
    finrank ℂ K.sections ≤ finrank ℂ (L.homLine K).sections +
      finrank ℂ (moduleCohomology (divisorModule s K) 0) := by
  rw [← K.cohomologyZero.finrank_eq, ← (L.homLine K).cohomologyZero.finrank_eq]
  let S := divisorSequence s K
  have hS : S.ShortExact := shortExact_divisorSequence K hs
  let : FiniteDimensional ℂ (moduleCohomology S.X₁ 0) := (L.homLine K).finiteDimensional_cohomology 0
  let : FiniteDimensional ℂ (moduleCohomology S.X₂ 0) := K.finiteDimensional_cohomology 0
  let : FiniteDimensional ℂ (moduleCohomology S.X₃ 0) := finiteDimensional_divisorModule s K 0
  have he := (moduleCohomologyMap 0 S.g).finrank_range_add_finrank_ker
  rw [(moduleCohomologyMap_exact hS 0).linearMap_ker_eq, add_comm] at he
  exact le_trans he.ge (add_le_add (LinearMap.finrank_range_le _) (Submodule.finrank_le _))

theorem finrank_power_succ_le (hs : Dense {x | s.val x ≠ 0})
    (ht : ∀ x, s.val x = 0 → t.val x ≠ 0) (n : ℕ) :
    finrank ℂ (L.power (n + 1 : ℕ)).sections ≤ finrank ℂ (L.power n).sections +
      finrank ℂ (moduleCohomology (divisorStructureModule s) 0) := by
  let U : Opens M := ⟨{x | t.val x ≠ 0}, L.isOpen_nonzero t⟩
  let K := L.power (n + 1 : ℕ)
  have hv : (K.restrict U).IsTrivial :=
    ⟨K.toOpen U (L.powSection t (n + 1)), fun y ↦ pow_ne_zero _ y.property⟩
  obtain ⟨e⟩ := trivial_divisorModule_of_isTrivial_restrict (s := s) ht hv
  obtain ⟨f⟩ := (picardClass_eq_iff (L.homLine K) (L.power n)).mp (by
    simp only [K, homLine, picardClass_tensor, picardClass_power, Nat.cast_add,
      Nat.cast_one, zpow_add, zpow_one]
    group)
  rw [(moduleCohomologyEquiv 0 e).finrank_eq,
    ← (f.sectionsEquiv.restrictScalars ℂ).finrank_eq]
  exact finrank_sections_le_add_divisor K hs

end ComplexGeometry.LineCocycle
