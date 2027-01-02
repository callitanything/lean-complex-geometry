module

import ComplexGeometry.Topology.FiberBundle.Restriction.TubeImage
import ComplexGeometry.Fibration.BaseChange.Tube.TubeRoot
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Surjectivity on every component of the central fiber of the root cover
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))

include hp hpr hc

theorem exists_rootPresentation_surjOn {U : Opens B} (b : U) (hU : IsConnected (U : Set B))
    (hu : (U : Set B) ⊆ (chartAt ℂ b.val).source)
    {Y : Type*} {f : ↥(fiberTube hp.continuous U) → Y}
    (hf : Surjective (f ∘ inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) b))
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val})) :
    let q := tubeProjection hp.continuous U
    ∃ D : RootPresentation E (fun x : fiberTube hp.continuous U ↦ curveParameter b.val (p x.val)),
      D.IsReduced ∧ ConnectedSpace D.Cover ∧ IsConnected (D.parameter ⁻¹' {0}) ∧
      D.parameter ⁻¹' {0} = D.projection ⁻¹' (q ⁻¹' {b}) ∧
      ∀ S ∈ analyticComponents E (D.parameter ⁻¹' {0}), D.projection '' S = q ⁻¹' {b} ∧
        SurjOn (f ∘ D.projection) S univ := by
  obtain ⟨D, hD, hconn, hzero, heq, hcomponents⟩ :=
    exists_rootPresentation_tube hp hpr hc b hU hu hi
  refine ⟨D, hD, hconn, hzero, heq, ?_⟩
  intro S hS
  have himage := hcomponents S hS
  exact ⟨himage, surjOn_of_image_tubeFiber ⟨p, hp.continuous⟩ b hf himage⟩

end ComplexGeometry
