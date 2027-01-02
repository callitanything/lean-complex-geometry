module

import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Cohomology.Basic
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic

/-!
# Bounding sections on a divisor by cohomology on the ambient manifold
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CategoryTheory

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {κ : Type*} {K : LineCocycle E M κ} {s : L.sections} {t : K.sections}

theorem finrank_divisorModule_zero_le (hs : Dense {x | s.val x ≠ 0})
    (K : LineCocycle E M κ) :
    finrank ℂ (moduleCohomology (divisorModule s K) 0) ≤
      finrank ℂ K.sections + finrank ℂ ((L.homLine K).cohomology 1) := by
  let S := divisorSequence s K
  have hS : S.ShortExact := shortExact_divisorSequence K hs
  let : FiniteDimensional ℂ (moduleCohomology S.X₂ 0) := K.finiteDimensional_cohomology 0
  let : FiniteDimensional ℂ (moduleCohomology S.X₃ 0) := finiteDimensional_divisorModule s K 0
  let : FiniteDimensional ℂ (moduleCohomology S.X₁ 1) := (L.homLine K).finiteDimensional_cohomology 1
  have h := (moduleCohomologyδ hS 0).finrank_range_add_finrank_ker
  rw [(moduleCohomologyMap_exact_δ hS 0).linearMap_ker_eq] at h
  rw [← K.cohomologyZero.finrank_eq]
  change finrank ℂ (moduleCohomology S.X₃ 0) ≤ finrank ℂ (moduleCohomology S.X₂ 0) +
    finrank ℂ (moduleCohomology S.X₁ 1)
  rw [← h, add_comm]
  exact add_le_add (LinearMap.finrank_range_le _) (Submodule.finrank_le _)

theorem finrank_divisorStructure_zero_le [ConnectedSpace M]
    (hs : Dense {x | s.val x ≠ 0}) :
    finrank ℂ (moduleCohomology (divisorStructureModule s) 0) ≤
      1 + finrank ℂ ((L.power (-1)).cohomology 1) := by
  have h := finrank_divisorModule_zero_le hs (trivial E M)
  rw [(isTrivial_trivial E M).finrank_eq_one, homLine,
    (moduleCohomologyEquiv 1 (L.power (-1)).tensorTrivial.moduleIso).finrank_eq] at h
  exact h

end ComplexGeometry.LineCocycle
