module

import ComplexGeometry.Fibration.BaseChange.Parameter.RootFiberHomeomorph
import ComplexGeometry.Topology.FiberBundle.LocalProduct.TubeHomeomorph
import ComplexGeometry.Fibration.Curve.OpenCurveParameter
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# The original fiber over a nonzero value of a root parameter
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

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] in
include hu in
theorem RootPresentation.exists_tubeFiberHomeomorph {z : ℂ} (hz : z ≠ 0)
    (a : U) (ha : curveParameter b a.val = z ^ D.multiplicity) :
    ∃ e : ↥(D.parameter ⁻¹' {z}) ≃ₜ ↥(p ⁻¹' {a.val}), ∀ r, (e r).val = (D.projection r.val).val := by
  obtain ⟨e, he⟩ := D.exists_fiberHomeomorph z hz
  have hset : (fun x : fiberTube hp.continuous U ↦ curveParameter b (p x.val)) ⁻¹' {z ^ D.multiplicity} =
      tubeProjection hp.continuous U ⁻¹' {a} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    rw [← ha]
    change curveParameter b (tubeProjection hp.continuous U x).val = curveParameter b a.val ↔
      tubeProjection hp.continuous U x = a
    exact (isOpenEmbedding_curveParameter hu).injective.eq_iff
  let g := (e.trans (Homeomorph.setCongr hset)).trans (tubeFiberHomeomorph hp.continuous a).symm
  refine ⟨g, ?_⟩
  intro r
  change (e r).val.val = (D.projection r.val).val
  exact congrArg Subtype.val (he r)

end ComplexGeometry
