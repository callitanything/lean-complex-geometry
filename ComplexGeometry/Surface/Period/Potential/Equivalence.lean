module

import ComplexGeometry.Surface.Period.Potential.Gluing
public import ComplexGeometry.Surface.Period.Potential.LinearCombination

/-!
# The global potential criterion
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace Filter Function Set
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology ContDiff Manifold
open ComplexGeometry

namespace ComplexGeometry.SurfaceAnalysis
namespace Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {ι : Type} {U : ι → Opens M}

set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

variable [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}

omit [T2Space M] [SigmaCompactSpace M] in
theorem imaginary_iff_potential (hU : iSup U = ⊤)
    {s : Split z} {t : Split w} {θ φ : M → E → ℝ} (hs : Represents s θ) (ht : Represents t φ) :
    HasImaginaryPrimitiveCombination z w ↔
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ HasPotential E (a • θ + b • φ) := by
  refine ⟨potential_of_imaginary hs ht, ?_⟩
  rintro ⟨a,b,hab,h⟩
  exact imaginary_of_potential hU hs ht hab h

theorem split_and_compare (hU : iSup U = ⊤)
    (hz : d (holomorphicAdditiveSheaf E M) U 1 z = 0)
    (hw : d (holomorphicAdditiveSheaf E M) U 1 w = 0) :
    ∃ (s : Split z) (t : Split w) (θ φ : M → E → ℝ),
      Represents s θ ∧ Represents t φ ∧
      (HasImaginaryPrimitiveCombination z w ↔
        ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ HasPotential E (a • θ + b • φ)) := by
  obtain ⟨s⟩ := exists_split hU hz
  obtain ⟨t⟩ := exists_split hU hw
  obtain ⟨θ,hθ⟩ := s.exists_defect hU
  obtain ⟨φ,hφ⟩ := t.exists_defect hU
  exact ⟨s,t,θ,φ,hθ,hφ,imaginary_iff_potential hU (s:=s) (t:=t) hθ hφ⟩

end Potentials
end ComplexGeometry.SurfaceAnalysis
