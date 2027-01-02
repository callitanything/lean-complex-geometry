module

import ComplexGeometry.Fibration.Bielliptic.Root.RootPair
import ComplexGeometry.Manifold.Submersion.PairSubmersion
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
import ComplexGeometry.LineBundle.Root.Presentation.Projection

/-!
# Regularity of the root parameter over the punctured disc
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [T2Space X] [T2Space B]
  {U : Opens B} {b : B} (hu : (U : Set B) ⊆ (chartAt ℂ b).source)
  (D : RootPresentation E (fun x : fiberTube hp.continuous U ↦ curveParameter b (p x.val)))
  {K : Submodule ℤ ℂ} [DiscreteTopology K] [IsZLattice ℝ K]
  {f : fiberTube hp.continuous U → EllipticQuotient K}
  (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)
  (hd : ∀ x, p x ∈ U → p x ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hF : ∀ a : B, ∀ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
    let A := regularFiberAtlas e hp a hd
    letI := A.chartedSpace
    IsBiellipticSurface F ↥(p ⁻¹' {a}))
  (hs : ∀ a : U, a.val ≠ b → Surjective (f ∘ fiberToTube hp a))

omit [T2Space X] [T2Space B] in
include hf hu hd hF hs in
theorem RootPresentation.surjective_mfderiv_parameter_off_zero (r : D.Cover) (hr : D.parameter r ≠ 0) :
    Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) D.parameter r) := by
  apply surjective_mfderiv_snd_of_pair (hf.comp D.isLocalDiffeomorph_projection.contMDiff)
    D.contMDiff_parameter
  exact D.surjective_mfderiv_biellipticPair e hp hf b hu hd
    (fun a _ h ↦ hF a.val h) hs r hr

end ComplexGeometry
