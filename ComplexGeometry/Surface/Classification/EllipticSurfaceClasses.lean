module

public import ComplexGeometry.Surface.Classification.AnalyticClasses
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Surface predicates attached to an elliptic fibration
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)

include f

omit [FiniteDimensional ℂ E] [T2Space B] in
theorem compactComplexSurface : IsCompactComplexSurface E X := by
  obtain ⟨b⟩ := f.nonempty
  obtain ⟨x,_⟩ := f.surjective b
  let : ConnectedSpace X := { toNonempty := ⟨x⟩ }
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,f.dimension⟩

omit [FiniteDimensional ℂ E] in
theorem ellipticSurface : IsEllipticSurface E X := by
  obtain ⟨_,_,_⟩ := f.base_properties
  exact ⟨f.compactComplexSurface,B,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,p,f⟩

omit [FiniteDimensional ℂ E] in
theorem properlyElliptic_iff :
    IsProperlyEllipticSurface E X ↔ kodairaDimension E X = 1 :=
  and_iff_right f.ellipticSurface

end ComplexGeometry.IsEllipticFibration
