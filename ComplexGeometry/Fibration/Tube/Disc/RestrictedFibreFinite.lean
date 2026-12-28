module

public import ComplexGeometry.Fibration.LocalProduct.RegularFibreHomology
public import ComplexGeometry.Topology.FibreBundle.LocalProduct.TubeHomeomorph
public import ComplexGeometry.Topology.Homology.Singular.SingularMap

/-!
# Finite generation on a regular fibre of the restricted map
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
theorem moduleFinite_firstHomology_restrictedFibre :
    Module.Finite ℤ (FirstHomology ↥(tubeProjection hp.continuous U ⁻¹' {a})) := by
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  let : Module.Finite ℤ (FirstHomology ↥(p ⁻¹' {a.val})) :=
    moduleFinite_integralHomology_regularFibre hp a.val hn ha 1
  exact Module.Finite.equiv (FirstHomology.homeomorphEquiv
    (tubeFibreHomeomorph hp.continuous a)).toIntLinearEquiv

end ComplexGeometry
