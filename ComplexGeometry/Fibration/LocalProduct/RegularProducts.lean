module

public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import ComplexGeometry.Fibration.LocalProduct.Ehresmann
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
import ComplexGeometry.Manifold.Chart.ChartCovers
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Product charts on open sets of regular values
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E D : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hpr : IsProperMap p) (hs : Surjective p)

include hp hpr hs

/-- The topological product charts supplied by Ehresmann's theorem. -/
theorem hasLocalProducts_of_submersion [SigmaCompactSpace X]
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    HasLocalProducts (⟨p, hp.continuous⟩ : C(X, B)) := by
  intro b
  obtain ⟨U, hb, e, he⟩ := exists_tubeProduct hp hpr hs hd b
  refine ⟨U, U.isOpen, hb, ⟨⟨e, ?_⟩⟩⟩
  intro x
  exact congrArg Subtype.val (he x)

theorem hasLocalProducts_tube {U : Opens B} [SecondCountableTopology U]
    (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    HasLocalProducts ((⟨p, hp.continuous⟩ : C(X, B)).restrictPreimage U) := by
  let : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace D B
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have hq := contMDiff_tubeProjection hp U
  have hpr' := isProperMap_tubeProjection hp.continuous hpr U
  have hs' := surjective_tubeProjection hp.continuous hs U
  let : SigmaCompactSpace (fiberTube hp.continuous U) := sigmaCompactSpace_of_properMap hpr'
  exact hasLocalProducts_of_submersion hq hpr' hs'
    (fun x ↦ surjective_mfderiv_tubeProjection hp x (hd x.val x.property))

end ComplexGeometry
