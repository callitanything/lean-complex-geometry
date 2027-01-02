module

import ComplexGeometry.Divisor.Restriction.DivisorTrace
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
public import ComplexGeometry.Divisor.Structure.DivisorFunctions
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Real first cohomology injects into cohomology of the full divisor
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

namespace LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} (s : L.sections) (Z : Set M)
  {P : Type} [AddCommGroup P] (c : P →+ ℂ)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [CompactSpace ↥Z] [PreconnectedSpace ↥Z]

theorem injective_H_one_constantToDivisor
    (hd : Dense {x | s.val x ≠ 0}) (hz : ∀ x ∈ Z, s.val x = 0)
    (hZ : IsAnalyticHypersurface E Z)
    (hi : Injective c) (hr : ∀ g, (c g).im = 0) :
    Injective (Sheaf.H.map (constantToDivisor s Z c) 1) := by
  intro x y hxy
  apply hZ.injective_H_one c hi hr
  rw [← constantToDivisor_comp_divisorToReduced s Z c hd hz,
    ← BaseMap.map_compose, ← BaseMap.map_compose, hxy]

variable [PreconnectedSpace M]

theorem injective_H_one_real_divisor
    (hs : s ≠ 0) (hZ : Z = {x | s.val x = 0}) :
    Injective (Sheaf.H.map (constantToDivisor s Z Complex.ofRealCLM.toLinearMap.toAddMonoidHom) 1) := by
  apply injective_H_one_constantToDivisor s Z _ (L.dense_nonzero hs)
  · intro x hx
    simpa only [hZ, mem_ofPred_eq] using hx
  · rw [hZ]
    exact LineCocycle.isAnalyticHypersurface_zero hs
  · exact Complex.ofReal_injective
  · intro g
    exact Complex.ofReal_im g

end LineCocycle

end ComplexGeometry
