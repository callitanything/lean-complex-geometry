module

import ComplexGeometry.Fibration.LocalProduct.RegularFiberHomology
import ComplexGeometry.Topology.FiberBundle.LocalProduct.TubeHomeomorph
import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Finite generation on a regular fiber of the restricted map
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E D : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p) (hpr : IsProperMap p) {U : Opens B} (a : U)
  (hn : ∃ x, p x = a.val)
  (ha : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

include hpr hn ha in
theorem moduleFinite_firstHomology_restrictedFiber :
    Module.Finite ℤ (FirstHomology ↥(tubeProjection hp.continuous U ⁻¹' {a})) := by
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  let : Module.Finite ℤ (FirstHomology ↥(p ⁻¹' {a.val})) :=
    moduleFinite_integralHomology_regularFiber hp a.val hn ha 1
  exact Module.Finite.equiv (FirstHomology.homeomorphEquiv
    (tubeFiberHomeomorph hp.continuous a)).toIntLinearEquiv

end ComplexGeometry
