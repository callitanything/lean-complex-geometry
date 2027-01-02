module

import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
import ComplexGeometry.Surface.Elliptic.Canonical.FibrationFormula
import ComplexGeometry.Surface.Elliptic.Canonical.PowerEvaluation
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberDenominator

/-!
# A positive canonical power pulled back from the base curve
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p)

include f hm

/-- Take the common denominator of the geometric fiber corrections.
Evaluation is invertible at every point in this degree. -/
theorem exists_canonical_power_pullback :
    ∃ (n : ℕ) (ι : Type) (A : LineCocycle ℂ B ι), 0 < n ∧
      Nonempty ((A.pullback f.holomorphic).Iso ((canonicalLine E X).power n)) := by
  obtain ⟨_,_,_⟩ := f.base_properties
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  obtain ⟨R,⟨ρ⟩,_⟩ := f.exists_canonical_formula hm
  let Q := multipleFiberCorrection f.holomorphic f.surjective
  let n := CurveDivisor.commonDenominator Q
  have hn : 0 < n := CurveDivisor.commonDenominator_pos Q
  have hv := (commonDenominator_multipleFiberCorrection_dvd_iff
    f.holomorphic f.surjective n).mp dvd_rfl
  obtain ⟨ψ,_,he⟩ := exists_elliptic_power_evaluation f.holomorphic e c hd hc hg hm
    f.surjective ρ n
  exact ⟨n,_,_,hn,⟨evaluationHom f.holomorphic ψ.hom,(he hn).mpr hv⟩⟩

end ComplexGeometry.IsEllipticFibration
