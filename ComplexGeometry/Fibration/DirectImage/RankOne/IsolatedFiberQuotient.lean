module

import ComplexGeometry.Sheaf.Support.IsolatedStalk
import ComplexGeometry.LineBundle.Cohomology.CoherentPullbackQuotient
public import ComplexGeometry.Curve.Normalization.Defect.FiberQuotient

/-!
# Local finiteness for the obstruction to extending germs from a fiber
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
variable [T2Space B] [T2Space M]

namespace holomorphicGerms

theorem finiteDimensional_fiberQuotient_of_isolated (hp : IsProperMap i)
    (hf : (i ⁻¹' {x}).Finite)
    (ho : ∀ᶠ y in 𝓝[≠] x, Subsingleton ↥(i ⁻¹' {y}) ∧
      ∀ b, i b = y → Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b)) :
    FiniteDimensional ℂ (fiberQuotient hi x) := by
  let K := LineCocycle.trivial E M
  obtain ⟨U,hU,hu,hx⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp ho)
  let V : Opens M := ⟨U,hu⟩
  have := (K.isCoherent_pullbackQuotient hi hp).finiteDimensional_moduleStalk_of_isolated
    (show x ∈ V from hx) (by
      intro y hy hne
      obtain ⟨hs,hd⟩ := hU hy hne
      have ht : (i ⁻¹' {y}).Finite := Set.toFinite _
      exact (K.subsingleton_pullbackQuotient_stalk_iff hi hp.isClosedMap ht).mpr ⟨hs,hd⟩)
  exact Module.Finite.of_surjective _
    (K.pullbackQuotientStalkEquiv hi hp.isClosedMap hf).surjective

end holomorphicGerms

end ComplexGeometry
