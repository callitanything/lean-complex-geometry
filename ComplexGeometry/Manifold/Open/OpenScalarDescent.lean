module

public import ComplexGeometry.Curve.Chart.CurveHolomorphic

/-!
# Testing a scalar transition on the open image of a holomorphic map
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E D X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [SecondCountableTopology X] (d : E ≃ₗ[ℂ] D × ℂ)

include d in
theorem contDiffOn_of_comp_open_scalar {f : X → ℂ} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f)
    (ho : IsOpenMap f) {S : Set ℂ} (hS : IsOpen S) (hr : S ⊆ range f) {g : ℂ → ℂ}
    (hg : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g ∘ f) (f ⁻¹' S)) :
    ContDiffOn ℂ ∞ g S := by
  let V : Opens ℂ := ⟨range f,ho.isOpen_range⟩
  let p : X → V := rangeFactorization f
  have hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p := (ContMDiff.subtypeVal_comp_iff V _).mp hf
  have hop : IsOpenMap p := ho.codRestrict _
  have h : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ (g ∘ (Subtype.val : V → ℂ))
      ((Subtype.val : V → ℂ) ⁻¹' S) :=
    (contMDiffOn_comp_curve_iff d hp hop rangeFactorization_surjective
      (hS.preimage continuous_subtypeVal)).mp hg
  suffices ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ g S from this.contDiffOn
  intro z hz
  let y : V := ⟨z,hr hz⟩
  have hy := (h y hz).contMDiffAt ((hS.preimage continuous_subtypeVal).mem_nhds hz)
  exact (contMDiffAt_subtype_iff.mp hy).contMDiffWithinAt

end ComplexGeometry
