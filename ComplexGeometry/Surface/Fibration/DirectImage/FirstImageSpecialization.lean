module

public import ComplexGeometry.Surface.Fibration.BaseChange.FibreFirstBaseChange
public import ComplexGeometry.Fibration.Parameter.FibreParameterGerm
public import ComplexGeometry.Sheaf.Module.Local.ModuleFibre

/-!
# Specialization and base change on the full Cartier fibre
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

open LineCocycle holomorphicGerms Module

include hpr hc d in
theorem injective_parameter_holomorphicFirstDirectImage :
    Injective (fun v : moduleStalk (holomorphicFirstDirectImage hp) b ↦ parameter b • v) := by
  have he := injective_smul_fibreParameter_first hp b le_rfl hpr hc d
    (CurveDivisor.mem_domain (CurveDivisor.point b) b)
  rw [← ofOpen_fibreParameter b le_rfl (CurveDivisor.mem_domain (CurveDivisor.point b) b)]
  exact he

omit [T2Space X] in
include hpr hc in
theorem ker_firstImageFibreRestriction :
    LinearMap.ker (firstImageFibreRestriction hp b) =
      moduleFibreKernel (holomorphicFirstDirectImage hp) b := by
  have he := exact_fibreParameter_first hp b hpr hc le_rfl
    (CurveDivisor.mem_domain (CurveDivisor.point b) b)
  ext v
  rw [LinearMap.mem_ker, mem_moduleFibreKernel_iff,
    ← ofOpen_fibreParameter b le_rfl (CurveDivisor.mem_domain (CurveDivisor.point b) b)]
  exact he v

/-- Specialization of the first direct image at any point computes
the cohomology of the Cartier fibre with its given multiplicities. -/
def firstImageBaseChange (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
    (d : finrank ℂ E = 2) :
    moduleFibre (holomorphicFirstDirectImage hp) b ≃ₗ[ℂ]
      moduleCohomology (divisorStructureModule (fibreDivisorSection hp b)) 1 :=
  (Submodule.quotEquivOfEq _ _ (ker_firstImageFibreRestriction hp b hpr hc).symm).trans
    ((firstImageFibreRestriction hp b).quotKerEquivOfSurjective
      (surjective_firstImageFibreRestriction hp b hpr hc d))

include hpr hc d in
theorem firstImageBaseChange_apply (v : moduleStalk (holomorphicFirstDirectImage hp) b) :
    firstImageBaseChange hp b hpr hc d (moduleFibreMap _ b v) =
      firstImageFibreRestriction hp b v := rfl

variable [CompactSpace X] [CompactSpace B] [ConnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (c : B) (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

include hc in
theorem finrank_moduleFibre_holomorphicFirstDirectImage :
    finrank ℂ (moduleFibre (holomorphicFirstDirectImage hp) b) =
      (regularFibreAtlas e hp c hd).genus := by
  have hdim : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  exact (firstImageBaseChange hp b hp.continuous.isProperMap hc hdim).finrank_eq.trans
    (finrank_divisorStructure_fibre_eq_genus hp c hc e hd b)

end ComplexGeometry
