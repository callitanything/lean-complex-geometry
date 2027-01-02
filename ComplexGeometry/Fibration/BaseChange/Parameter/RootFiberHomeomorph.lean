module

import ComplexGeometry.LineBundle.Root.Presentation.Projection
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
public import ComplexGeometry.LineBundle.Root.Presentation.Basic

/-!
# The projection on nonzero fibers of a root coordinate
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)

theorem exists_fiberHomeomorph [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (z : ℂ) (hz : z ≠ 0) :
    ∃ e : ↥(D.parameter ⁻¹' {z}) ≃ₜ ↥(f ⁻¹' {z ^ D.multiplicity}),
      ∀ r, (e r).val = D.projection r.val := by
  have hmem (r : ↥(D.parameter ⁻¹' {z})) : D.projection r.val ∈ f ⁻¹' {z ^ D.multiplicity} := by
    change f (D.projection r.val) = z ^ D.multiplicity
    rw [← D.parameter_pow r.val]
    rw [show D.parameter r.val = z from r.property]
  let j : ↥(D.parameter ⁻¹' {z}) → ↥(f ⁻¹' {z ^ D.multiplicity}) :=
    fun r ↦ ⟨D.projection r.val, hmem r⟩
  have hj : Bijective j := by
    constructor
    · intro r t he
      apply Subtype.ext
      obtain ⟨q, hq, huniq⟩ := D.existsUnique_over_ne_zero (D.projection r.val) z hz
        (by rw [← D.parameter_pow r.val]; exact congrArg (fun w : ℂ ↦ w ^ D.multiplicity) r.property.symm)
      apply (huniq r.val ⟨rfl, r.property⟩).trans
      apply (huniq t.val ?_).symm
      exact ⟨(congrArg Subtype.val he).symm, t.property⟩
    · intro x
      obtain ⟨r, hr, _⟩ := D.existsUnique_over_ne_zero x.val z hz x.property.symm
      exact ⟨⟨r, hr.2⟩, Subtype.ext hr.1⟩
  have hc : IsClosed (D.parameter ⁻¹' {z}) :=
    isClosed_singleton.preimage D.contMDiff_parameter.continuous
  have hjc : Continuous j :=
    ((D.isProperMap_projection.continuous.comp continuous_subtypeVal).subtype_mk hmem)
  have hjclosed : IsClosedMap j :=
    ((D.isProperMap_projection.isClosedMap.comp hc.isClosedEmbedding_subtypeVal.isClosedMap).codRestrict hmem)
  exact ⟨(Equiv.ofBijective j hj).toHomeomorphOfContinuousClosed hjc hjclosed, fun _ ↦ rfl⟩

end RootPresentation

end ComplexGeometry
