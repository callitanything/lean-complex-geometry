module

import ComplexGeometry.Manifold.Embedding.EmbeddedProjection
public import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Fibration.BaseChange.Tube.RootTubeHomeomorph
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.LineBundle.Root.Presentation.Projection

/-!
# The projection identifies the intrinsic complex structures of regular fibers
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [T2Space X] [T2Space B]
  {U : Opens B} {b : B} (hu : (U : Set B) ⊆ (chartAt ℂ b).source)
  (D : RootPresentation E (fun x : fiberTube hp.continuous U ↦ curveParameter b (p x.val)))

omit [T2Space B] in
include hu in
theorem RootPresentation.exists_tubeFiberDiffeomorph {z : ℂ} (hz : z ≠ 0)
    (a : U) (ha : curveParameter b a.val = z ^ D.multiplicity)
    (hd : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hs : ∀ r, D.parameter r = z → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) D.parameter r)) :
    let A := regularFiberAtlas e D.contMDiff_parameter z hs
    let C := regularFiberAtlas e hp a.val hd
    letI := A.chartedSpace
    letI := C.chartedSpace
    ∃ u : ↥(D.parameter ⁻¹' {z}) ≃ₘ^∞⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ ↥(p ⁻¹' {a.val}),
      ∀ r, (u r).val = (D.projection r.val).val := by
  let A := regularFiberAtlas e D.contMDiff_parameter z hs
  let C := regularFiberAtlas e hp a.val hd
  let := A.chartedSpace
  let := C.chartedSpace
  obtain ⟨v, hv⟩ := D.exists_tubeFiberHomeomorph hp hu hz a ha
  have hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞
      (fun r : D.Cover ↦ (D.projection r).val) :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtypeVal (fiberTube hp.continuous U))
      D.isLocalDiffeomorph_projection
  exact A.exists_diffeomorph_of_projection C hπ v hv

end ComplexGeometry
