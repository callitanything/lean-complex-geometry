module

import ComplexGeometry.Fibration.BaseChange.Tube.RootTubeDiffeomorph
import ComplexGeometry.Surface.Bielliptic.Classification.Equivalence
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# The nonzero fibers of a root parameter remain bi-elliptic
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
theorem RootPresentation.bielliptic_parameter_fiber {z : ℂ} (hz : z ≠ 0)
    (a : U) (ha : curveParameter b a.val = z ^ D.multiplicity)
    (hd : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hF : let C := regularFiberAtlas e hp a.val hd
          letI := C.chartedSpace
          IsBiellipticSurface F ↥(p ⁻¹' {a.val}))
    (hs : ∀ r, D.parameter r = z → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) D.parameter r)) :
    let A := regularFiberAtlas e D.contMDiff_parameter z hs
    letI := A.chartedSpace
    IsBiellipticSurface F ↥(D.parameter ⁻¹' {z}) := by
  let A := regularFiberAtlas e D.contMDiff_parameter z hs
  let C := regularFiberAtlas e hp a.val hd
  let := A.chartedSpace
  let := C.chartedSpace
  let := A.isManifold
  obtain ⟨v, _⟩ := D.exists_tubeFiberDiffeomorph e hp hu hz a ha hd hs
  exact hF.of_diffeomorph v.symm

end ComplexGeometry
