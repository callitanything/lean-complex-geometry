module

import ComplexGeometry.Fibration.Bielliptic.Fiber.TubePair
import ComplexGeometry.Fibration.BaseChange.Parameter.RootPair
import ComplexGeometry.Curve.Chart.OpenParameterChart
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter

/-!
# Joint submersion for the elliptic map and the new root parameter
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
  {U : Opens B} {K : Submodule ℤ ℂ} [DiscreteTopology K] [IsZLattice ℝ K]
  {f : fiberTube hp.continuous U → EllipticQuotient K}
  (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)

include hf in
theorem RootPresentation.surjective_mfderiv_biellipticPair (b : B)
    (hU : (U : Set B) ⊆ (chartAt ℂ b).source)
    (hd : ∀ x, p x ∈ U → p x ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hF : ∀ a : U, a.val ≠ b → ∀ h : ∀ x, p x = a.val →
          Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      let A := regularFiberAtlas e hp a.val h
      letI := A.chartedSpace
      IsBiellipticSurface F ↥(p ⁻¹' {a.val}))
    (hs : ∀ a : U, a.val ≠ b → Surjective (f ∘ fiberToTube hp a))
    (D : RootPresentation E (fun x : fiberTube hp.continuous U ↦ curveParameter b (p x.val)))
    (r : D.Cover) (hr : D.parameter r ≠ 0) :
    Surjective (mfderiv 𝓘(ℂ, E) (𝓘(ℂ).prod 𝓘(ℂ))
      (fun y ↦ (f (D.projection y), D.parameter y)) r) := by
  have hne : p (D.projection r).val ≠ b := by
    intro he
    apply hr
    apply (D.parameter_eq_zero_iff r).mpr
    rw [he, curveParameter_self]
  exact D.surjective_mfderiv_pair
    (p := tubeProjection hp.continuous U) (a := fun y : U ↦ curveParameter b y.val)
    (contMDiff_tubeProjection hp U) hf hr
    (isLocalDiffeomorphAt_openCurveParameter hU _)
    (surjective_mfderiv_pair_off_bielliptic e hp hf b hd hF hs (D.projection r) hne)

end ComplexGeometry
