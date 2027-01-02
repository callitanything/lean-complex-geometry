module

public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
import ComplexGeometry.Fibration.Curve.OpenCurveParameter

/-!
# The unique base value determined by a nonzero root parameter
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [T2Space X] [T2Space B]
  {U : Opens B} {b : B} (hu : (U : Set B) ⊆ (chartAt ℂ b).source)
  (D : RootPresentation E (fun x : fiberTube hp.continuous U ↦ curveParameter b (p x.val)))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space X] [T2Space B] in
include hu in
theorem RootPresentation.exists_tube_value {z : ℂ} (hz : z ≠ 0) (hex : z ∈ Set.range D.parameter) :
    ∃! a : U, a.val ≠ b ∧ curveParameter b a.val = z ^ D.multiplicity := by
  obtain ⟨r, hr⟩ := hex
  let a : U := tubeProjection hp.continuous U (D.projection r)
  have ha : curveParameter b a.val = z ^ D.multiplicity := by
    have h := D.parameter_pow r
    rw [hr] at h
    exact h.symm
  have hne : a.val ≠ b := by
    intro h
    rw [h, curveParameter_self] at ha
    exact (pow_ne_zero D.multiplicity hz) ha.symm
  refine ⟨a, ⟨hne, ha⟩, ?_⟩
  intro c hc
  apply (isOpenEmbedding_curveParameter hu).injective
  exact hc.2.trans ha.symm

end ComplexGeometry
