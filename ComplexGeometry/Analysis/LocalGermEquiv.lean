module

public import SeveralComplexVariables.AnalyticGerm.RelativePrimality

/-!
# Pulling back analytic germs along local inverses

The functions may be total representatives of maps that are inverse
only near the marked points. No global homeomorphism is required.
-/

public section

open Function Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {x : E} {y : F} {φ : E → F} {ψ : F → E}

/-- The equivalence is characterized on every analytic representative. -/
theorem exists_localGermEquiv
    (hφ : AnalyticAt ℂ φ x) (hψ : AnalyticAt ℂ ψ y) (hxy : φ x = y)
    (hl : ∀ᶠ z in 𝓝 x, ψ (φ z) = z) (hr : ∀ᶠ z in 𝓝 y, φ (ψ z) = z) :
    ∃ e : AnalyticGerm ℂ y ≃ₐ[ℂ] AnalyticGerm ℂ x,
      ∀ (f : F → ℂ) (hf : AnalyticAt ℂ f y),
        e (ofAnalyticAt f hf) = ofAnalyticAt (f ∘ φ) (hf.comp_of_eq hφ hxy) := by
  have hyx : ψ y = x := by simpa only [hxy] using hl.self_of_nhds
  let a := pullbackOfEq φ hφ hxy
  let b := pullbackOfEq ψ hψ hyx
  have hab : a.comp b = AlgHom.id ℂ (AnalyticGerm ℂ x) := by
    apply AlgHom.ext
    intro q
    obtain ⟨f, hf, rfl⟩ := exists_rep q
    change a (b (ofAnalyticAt f hf)) = ofAnalyticAt f hf
    dsimp [a, b]
    rw [pullbackOfEq_ofAnalyticAt, pullbackOfEq_ofAnalyticAt]
    apply ofAnalyticAt_eq_iff.mpr
    filter_upwards [hl] with z hz
    simp [Function.comp_def, hz]
  have hba : b.comp a = AlgHom.id ℂ (AnalyticGerm ℂ y) := by
    apply AlgHom.ext
    intro q
    obtain ⟨f, hf, rfl⟩ := exists_rep q
    change b (a (ofAnalyticAt f hf)) = ofAnalyticAt f hf
    dsimp [a, b]
    rw [pullbackOfEq_ofAnalyticAt, pullbackOfEq_ofAnalyticAt]
    apply ofAnalyticAt_eq_iff.mpr
    filter_upwards [hr] with z hz
    simp [Function.comp_def, hz]
  refine ⟨AlgEquiv.ofAlgHom a b hab hba, ?_⟩
  intro f hf
  exact pullbackOfEq_ofAnalyticAt φ hφ hxy f hf

end ComplexGeometry
