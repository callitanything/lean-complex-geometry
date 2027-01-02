module

public import ComplexGeometry.Curve.Normalization.Defect.FiberQuotient
import ComplexGeometry.Sheaf.Cohomology.Compact.CompactSupportCohomology
import ComplexGeometry.Sheaf.Coherent.Grauert
import Oka.CoherentMaps
public import ComplexGeometry.Sheaf.Coherent.Basic

/-!
# Coherence and finite stalks for the obstruction to extending functions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]
variable [T2Space B] [T2Space M] (hp : IsProperMap i)

namespace LineCocycle

variable {κ : Type*} (K : LineCocycle E M κ)

include hp in
theorem isCoherent_pullbackQuotient : IsCoherent (K.pullbackQuotient hi) :=
  Oka.Grauert.cokernel_coherent _ K.isCoherent.isFiniteType
    ((K.pullback hi).isCoherent_directImage hi hp)

end LineCocycle

namespace holomorphicGerms

include hp in
theorem finiteDimensional_fiberQuotient_of_finite [SecondCountableTopology M]
    (hf : ∀ y, (i ⁻¹' {y}).Finite) {S : Set M} (hs : S.Finite)
    (ho : ∀ y ∉ S, Subsingleton ↥(i ⁻¹' {y}) ∧
      ∀ b, i b = y → Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b)) (x : M) :
    FiniteDimensional ℂ (fiberQuotient hi x) := by
  let K := LineCocycle.trivial E M
  have := (K.isCoherent_pullbackQuotient hi hp).finiteDimensional_moduleStalk_of_finite
    hs (fun y hy ↦ (K.subsingleton_pullbackQuotient_stalk_iff hi hp.isClosedMap (hf y)).mpr
      (ho y hy)) x
  exact Module.Finite.of_surjective _ (K.pullbackQuotientStalkEquiv hi hp.isClosedMap (hf x)).surjective

end holomorphicGerms

end ComplexGeometry
