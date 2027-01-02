module

public import ComplexGeometry.Surface.Period.Trace.Potentials
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
import ComplexGeometry.Surface.Period.Potential.ClosedCurvature
import ComplexGeometry.Surface.Period.Potential.LocalComparison

/-!
# Imaginary differences from solvability of trace equations
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison

open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}
local notation "C" => 𝓘(ℝ,ℂ)
variable [T2Space M]

variable [CompactSpace M] {ι : Type} [Fintype ι] (e : ι → M → E)

def SolvesTraces (e : ι → M → E) : Prop :=
  ∀ β γ : RoughForm J M ℝ 2, IsSmoothForm J ∞ β → IsSmoothForm J ∞ γ →
    TraceSolves e β γ

theorem compare_closed_of_traces (h : finrank ℂ E = 2)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (e i x) = 0) → l = 0)
    (hp : SolvesTraces e) (hU : iSup U = ⊤)
    (hz : d (holomorphicAdditiveSheaf E M) U 1 z = 0)
    (hw : d (holomorphicAdditiveSheaf E M) U 1 w = 0) :
    HasImaginaryPrimitiveCombination z w := by
  obtain ⟨s⟩ := exists_split hU hz
  obtain ⟨t⟩ := exists_split hU hw
  obtain ⟨η,-,hs⟩ := s.global_defect hU
  obtain ⟨ξ,-,ht⟩ := t.global_defect hU
  exact potential_of_trace e h hspan hU hs ht (Or.inl ⟨η,rfl⟩)
    (hp _ _ (derivative_smooth η).1 (derivative_smooth ξ).1)

theorem compare_square_of_traces (h : finrank ℂ E = 2)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (e i x) = 0) → l = 0)
    (hp : SolvesTraces e) : HasSquareImaginaryComparison E M := by
  intro U hU z w hz hw
  obtain ⟨S,s,t,hs,-⟩ := compare_square hU hz hw
  obtain ⟨β,hβ,hsq⟩ := square_attached S hU s hs
  obtain ⟨ξ,-,ht⟩ := t.global_defect hU
  exact potential_of_trace e h hspan hU hβ ht (Or.inr hsq)
    (hp _ _ (hβ.regularity hU).1 (derivative_smooth ξ).1)

end ComplexGeometry.SurfaceAnalysis.Potentials
