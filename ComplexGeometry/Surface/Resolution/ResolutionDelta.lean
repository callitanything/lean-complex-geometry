module

import ComplexGeometry.Surface.Normalization.Euler
import ComplexGeometry.Surface.Normalization.Local.ReducedBranches
import ComplexGeometry.Surface.Adjunction.SequenceGenus
import ComplexGeometry.Divisor.Hypersurface.Cohomology
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Normalization.TotalDelta
public import ComplexGeometry.Surface.Resolution.ResolutionCurve

/-!
# The delta sum and the multiplicities at the successive centers
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module
universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {ι : Type u}
  {L : LineCocycle E X ι} {s : L.sections}

namespace CurveResolution

variable (R : CurveResolution s)
variable [CompactSpace X] {Z : Set X} (hr : L.IsReducedSection s Z)

include hr

omit [CompactSpace X] in
theorem arithmeticGenus_strict :
    arithmeticGenus R.strict = 1 - structureEulerChar ℂ R.Curve := by
  exact (R.isDefiningSection_strict hr).arithmeticGenus_eq_one_sub R.holomorphic_inclusion
    R.closedEmbedding_inclusion R.injective_mfderiv_inclusion

theorem arithmeticGenus_eq_add_delta :
    arithmeticGenus s = arithmeticGenus R.strict + R.isCurveNormalization.totalDelta := by
  rw [R.arithmeticGenus_strict hr]
  have he : {y | s.val y = 0} = Z := Set.ext fun y ↦ hr.eq_zero_iff y
  subst Z
  exact R.isCurveNormalization.arithmeticGenus_eq R.dimension hr

/-- Count every center in the resolution, including infinitely near points. -/
theorem twice_totalDelta_eq :
    2 * R.isCurveNormalization.totalDelta =
      (R.multiplicities.map fun (m : ℕ) ↦ (m : ℤ) * (m - 1)).sum := by
  have he := R.sequence.arithmeticGenus_eq R.dense
  rw [R.arithmeticGenus_eq_add_delta hr] at he
  omega

end CurveResolution

end ComplexGeometry
