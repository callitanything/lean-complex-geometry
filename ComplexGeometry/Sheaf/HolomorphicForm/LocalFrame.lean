module

import ComplexGeometry.Sheaf.HolomorphicForm.DegreeOne
import ComplexGeometry.Sheaf.HolomorphicDeRham.LocalFrame
import ComplexGeometry.Sheaf.Module.Rank.LocalFrameComparison
public import ComplexGeometry.Sheaf.HolomorphicForm.Basic
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames

/-!
# Local frames for holomorphic one-forms

The covector description gives finite local frames for the sheaf of one-forms.
The model and the manifold lie in `Type` as required by the sheaves of forms.
-/

public section

open scoped ContDiff Manifold

namespace ComplexGeometry.HolomorphicForm

/-- On a finite-dimensional complex manifold, one-forms have local frames of rank
  equal to the complex dimension. -/
theorem hasLocalFrames_one (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ,E) ∞ X] :
    HolomorphicModule.HasLocalFrames (moduleSheaf E X 1) (Module.finrank ℂ E) :=
  (HolomorphicDeRham.hasLocalFrames E X).of_iso ⟨oneIso E X⟩

end ComplexGeometry.HolomorphicForm
