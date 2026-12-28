module

public import ComplexGeometry.Surface.Fibration.BaseChange.FibreBoundaryVanishing
public import ComplexGeometry.Surface.Fibration.BaseChange.FibreIdealIndex

/-!
# Base change for the first cohomology of a full surface fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  [PreconnectedSpace X] (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  (d : Module.finrank ℂ E = 2)

open Module LineCocycle holomorphicGerms
open scoped moduleStalk

/-- Base change on the full fibre using the quotient by the fibre ideal. -/
def fibreIdealFirstCokernelEquiv (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
    (d : finrank ℂ E = 2) :
    fibreIdealFirstCokernel hp b ≃ₗ[ℂ]
      moduleCohomology (divisorStructureModule (fibreDivisorSection hp b)) 1 :=
  (Submodule.quotEquivOfEq _ _ (exact_firstImageFibreRestriction hp b hpr hc).linearMap_ker_eq.symm).trans
    ((firstImageFibreRestriction hp b).quotKerEquivOfSurjective
      (surjective_firstImageFibreRestriction hp b hpr hc d))

include hpr hc d in
theorem fibreIdealFirstCokernelEquiv_mk (v : moduleStalk (holomorphicFirstDirectImage hp) b) :
    fibreIdealFirstCokernelEquiv hp b hpr hc d (Submodule.Quotient.mk v) =
      firstImageFibreRestriction hp b v := rfl

omit [T2Space X] in
include hpr hc in
theorem exact_fibreParameter_first {D : Opens B}
    (i : D ≤ (CurveDivisor.line (CurveDivisor.point b)).domain b) (hb : b ∈ D) :
    Function.Exact (fun v : moduleStalk (holomorphicFirstDirectImage hp) b ↦
      ofOpen ℂ hb (fibreParameter b i) • v) (firstImageFibreRestriction hp b) := by
  obtain ⟨σ,hσ,he⟩ := exists_bijective_fibreIdealStalkMap hp b i hb 1
  intro v
  refine (exact_firstImageFibreRestriction hp b hpr hc v).trans ⟨?_,?_⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨u,rfl⟩ := hσ.2 w
    exact ⟨u,(he u).symm⟩
  · rintro ⟨w,rfl⟩
    exact ⟨σ w,he w⟩

variable [CompactSpace X] [CompactSpace B] [ConnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (c : B) (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

include hc in
theorem finrank_fibreIdealFirstCokernel_eq_genus :
    finrank ℂ (fibreIdealFirstCokernel hp b) = (regularFibreAtlas e hp c hd).genus := by
  have hdim : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  exact (finrank_fibreIdealFirstCokernel_eq_genus_iff hp b hc e c hd).mpr
    (surjective_firstImageFibreRestriction hp b hp.continuous.isProperMap hc hdim)

end ComplexGeometry
