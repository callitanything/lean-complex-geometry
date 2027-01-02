module

import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import ComplexGeometry.Divisor.Reduced.ReducedPowerIso
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι κ : Type} {F : LineCocycle E X ι} {T : LineCocycle E X κ}
  {s : F.sections} {S : Set X}

omit [T2Space X] in
/-- On a surface with one irreducible curve, every effective line is a
nonnegative power of the reduced line of that curve. -/
theorem IsReducedSection.exists_powerIso_of_unique_curve
    (hr : F.IsReducedSection s S) (hS : IsAnalyticHypersurface E S)
    (hi : IsIrreducibleAnalyticSubset E S)
    (hunique : ∀ Z : Set X, IsAnalyticHypersurface E Z →
      IsIrreducibleAnalyticSubset E Z → Z = S)
    {u : T.sections} (hu : u ≠ 0) :
    ∃ (n : ℕ) (e : (F.power n).Iso T), e.hom.mapSections (F.powSection s n) = u := by
  apply hr.exists_powerIso hS hi hu
  intro x hx
  let D := IsCompactDivisor.of_dense (T.dense_nonzero hu)
  obtain ⟨j,hj⟩ := D.exists_component hx
  rw [← hunique j.val (D.component j) j.property.1.1]
  exact hj

end ComplexGeometry.LineCocycle
