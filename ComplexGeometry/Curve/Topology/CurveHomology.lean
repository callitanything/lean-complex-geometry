module

import ComplexGeometry.Fibration.RegularValue.CurveCriticalValues
import ComplexGeometry.Fibration.Curve.CurveSurjection
import ComplexGeometry.Manifold.Topology.SimplyConnectedOpen
import ComplexGeometry.Topology.Covering.Components.ProjectedLoops
import ComplexGeometry.Topology.Homology.DegreeOne.HomologySurjection
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import ComplexGeometry.Topology.Map.Connected.DenseFibers

/-!
# Connected fibers and degree-one invariants over a curve

The regular fibers need only be preconnected. Properness is used
for the individual singular fibers, and is unnecessary for the
surjectivity assertions.
-/

public section

open Function Set TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry

universe u

variable {E : Type*} {M B : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [SecondCountableTopology M] [ConnectedSpace M] [T2Space B] [Nontrivial B]
  (hs : Surjective p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

include hp hs hconn

/-- All fibers are connected, even at critical values. -/
theorem isConnected_fiber_curve [T2Space M] (hpr : IsProperMap p) (b : B) :
    IsConnected (p ⁻¹' {b}) := by
  have hd : Dense {b : B | IsPreconnected (p ⁻¹' {b})} :=
    (dense_regularValues_curve hp).mono (fun b hb ↦ hconn b hb)
  refine ⟨?_, isPreconnected_fiber_of_dense hpr (isOpenMap_of_surjective_to_curve hp hs) hd b⟩
  obtain ⟨x, hx⟩ := hs b
  exact ⟨x, hx⟩

theorem surjective_fundamentalGroup_map_curve (x : M) :
    Surjective (FundamentalGroup.map (⟨p, hp.continuous⟩ : C(M, B)) x) := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  have hd : Dense {b : B | IsPreconnected (p ⁻¹' {b})} :=
    (dense_regularValues_curve hp).mono (fun b hb ↦ hconn b hb)
  exact surjective_fundamentalGroup_map_of_dense_fibers hp.continuous
    (isOpenMap_of_surjective_to_curve hp hs) hs hd (exists_simplyConnected_open_of_real_model ℂ) x

theorem surjective_firstHomology_map_curve :
    Surjective (FirstHomology.map (⟨p, hp.continuous⟩ : C(M, B))) := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let : PathConnectedSpace B := hs.pathConnectedSpace hp.continuous
  obtain ⟨x⟩ : Nonempty M := inferInstance
  exact surjective_firstHomology_map_of_fundamentalGroup
    (surjective_fundamentalGroup_map_curve hp hs hconn x)

theorem firstBettiNumber_le_curve : firstBettiNumber B ≤ firstBettiNumber M := by
  exact firstBettiNumber_le_of_surjective_firstHomology
    (surjective_firstHomology_map_curve hp hs hconn)

end ComplexGeometry
