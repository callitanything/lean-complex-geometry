module

import ComplexGeometry.Fibration.Plane.PlaneFiber
import ComplexGeometry.Topology.Map.Connected.ProperTrace
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeFiberSurjectivity
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# First homology of an open tube over a topological disc
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) (b : U)
  (hd : ∀ x, p x ∈ U → p x ≠ b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (a : U) (ha : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

include hpr hs e hd ha in
theorem surjective_rationalHomology_inclusionInTube
    (hc : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y})) :
    Surjective (RationalHomology.map (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1) := by
  let : ConnectedSpace U := e.connectedSpace_iff.mpr inferInstance
  have hU : IsConnected (U : Set B) := isConnected_iff_connectedSpace.mpr inferInstance
  have hf (y : B) (hy : y ∈ U) : IsConnected (p ⁻¹' {y}) :=
    ⟨hs y, hc y hy⟩
  let : ConnectedSpace (fiberTube hp.continuous U) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_preimage_of_closedMap hpr.isClosedMap hU hf)
  let q := tubeProjection hp.continuous U
  have hq := contMDiff_tubeProjection hp U
  have hqc : IsPreconnected (q ⁻¹' {a}) :=
    (isConnected_fiber_tubeProjection hp.continuous a (hf a a.property)).isPreconnected
  apply (surjective_inclusionInTube_iff (⟨p, hp.continuous⟩ : C(M, B)) a).mpr
  exact surjective_rationalHomology_fiber_plane hq b e
    (isProperMap_tubeProjection hp.continuous hpr U)
    (surjective_tubeProjection hp.continuous hs U)
    (fun x hx ↦ surjective_mfderiv_tubeProjection hp x
      (hd x.val x.property (fun h ↦ hx (Subtype.ext h)))) a
    (fun x hx ↦ surjective_mfderiv_tubeProjection hp x
      (ha x.val (congrArg Subtype.val hx))) hqc

end ComplexGeometry
