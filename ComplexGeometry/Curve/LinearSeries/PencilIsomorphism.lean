module

import ComplexGeometry.Curve.Sphere.LineBundle.DegreeOneMap
import ComplexGeometry.LineBundle.Meromorphic.PencilLine
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.LineBundle.Meromorphic.PencilMap

/-!
# A pencil of degree one on a compact curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open RiemannSphere

open scoped RiemannSphere

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {s t : L.sections} (h : commonZeros s t = ∅)
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {i : B → M} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
  (hd : (L.pullback hi).degree = 1)

include hd in
/-- Restrict the original ratio, retaining the same target coordinate. -/
theorem pencilMap_degree_one :
    Bijective (pencilMap s t h ∘ i) ∧
      ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) (pencilMap s t h ∘ i) x) := by
  obtain ⟨e,_,_⟩ := existsUnique_pencilMap_iso s t h
  have hp := contMDiff_pencilMap s t h
  have he : (hyperplane.pullback (hp.comp hi)).degree = 1 := by
    exact (e.pullback hi).degree_eq.symm.trans hd
  exact ⟨bijective_of_degree_one _ he, injective_mfderiv_of_degree_one _ he⟩

end ComplexGeometry.LineCocycle
