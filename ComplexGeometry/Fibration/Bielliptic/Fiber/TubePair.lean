module

import ComplexGeometry.Fibration.Bielliptic.Fiber.FiberPair
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.EllipticBundle.Coordinates

/-!
# Joint submersion over a punctured open set with bi-elliptic fibers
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
theorem surjective_mfderiv_pair_off_bielliptic (b : B)
    (hd : ∀ x, p x ∈ U → p x ≠ b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hF : ∀ a : U, a.val ≠ b → ∀ h : ∀ x, p x = a.val →
          Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      let A := regularFiberAtlas e hp a.val h
      letI := A.chartedSpace
      IsBiellipticSurface F ↥(p ⁻¹' {a.val}))
    (hs : ∀ a : U, a.val ≠ b → Surjective (f ∘ fiberToTube hp a))
    (x : fiberTube hp.continuous U) (hx : p x.val ≠ b) :
    Surjective (mfderiv 𝓘(ℂ, E) (𝓘(ℂ).prod 𝓘(ℂ))
      (fun y ↦ (f y, tubeProjection hp.continuous U y)) x) := by
  let a := tubeProjection hp.continuous U x
  have ha : a.val ≠ b := hx
  have hda : ∀ z, p z = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p z) := by
    intro z hz
    apply hd z
    · rw [hz]; exact a.property
    · rw [hz]; exact ha
  exact surjective_mfderiv_pair_of_biellipticFiber e hp hf a hda
    (hF a ha hda) (hs a ha) x rfl

end ComplexGeometry
