module

import ComplexGeometry.Topology.FiberBundle.Exact.TrivialFiberHomology
import ComplexGeometry.Surface.Ruled.BundleCriterion
import ComplexGeometry.Curve.Sphere.SimplyConnected
import ComplexGeometry.Fibration.LocalProduct.RegularProducts
import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Manifold.FiberBundle.BundleSubmersion

/-!
# Integral first homology of a holomorphic projective line bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] {p : M → B}

omit [ConnectedSpace M] in
theorem IsHolomorphicFiberBundle.bijective_firstHomology_of_sphere
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) :
    Bijective (FirstHomology.map (⟨p,h.1.continuous⟩ : C(M,B))) := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  let := ChartedSpace.locallyPathConnectedSpace ℂ B
  let : PathConnectedSpace B := PathConnectedSpace.of_locallyPathConnectedSpace
  have ht : SimplyConnectedSpace ↥(p ⁻¹' {b}) := by
    obtain ⟨i,hi,he⟩ := h.rational_fibers b
    rw [← he]
    let := RiemannSphere.simplyConnected
    exact hi.embedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have := subsingleton_firstHomology_of_simplyConnected ↥(p ⁻¹' {b})
  exact (hasLocalProducts_of_submersion h.1 h.1.continuous.isProperMap h.2.1
    h.surjective_mfderiv).bijective_firstHomology b

omit [ConnectedSpace M] in
theorem IsHolomorphicFiberBundle.firstBettiNumber_eq_of_sphere
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) :
    firstBettiNumber M = firstBettiNumber B :=
  bettiNumber_eq_of_equiv M (n := 1) (AddEquiv.ofBijective _ h.bijective_firstHomology_of_sphere)

end ComplexGeometry
