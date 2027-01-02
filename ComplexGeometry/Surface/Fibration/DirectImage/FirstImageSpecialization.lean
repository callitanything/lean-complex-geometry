module

import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstBaseChange
import ComplexGeometry.Fibration.Parameter.FiberParameterGerm
public import ComplexGeometry.Sheaf.Module.Local.ModuleFiber
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberBoundaryVanishing
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Surface.Fibration.BaseChange.FiberImageScalar
import ComplexGeometry.Surface.Fibration.Divisor.FiberGenus

/-!
# Specialization and base change on the full Cartier fiber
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
  have he := injective_smul_fiberParameter_first hp b le_rfl hpr hc d
    (CurveDivisor.mem_domain (CurveDivisor.point b) b)
  rw [← ofOpen_fiberParameter b le_rfl (CurveDivisor.mem_domain (CurveDivisor.point b) b)]
  exact he

omit [T2Space X] in
include hpr hc in
theorem ker_firstImageFiberRestriction :
    LinearMap.ker (firstImageFiberRestriction hp b) =
      moduleFiberKernel (holomorphicFirstDirectImage hp) b := by
  have he := exact_fiberParameter_first hp b hpr hc le_rfl
    (CurveDivisor.mem_domain (CurveDivisor.point b) b)
  ext v
  rw [LinearMap.mem_ker, mem_moduleFiberKernel_iff,
    ← ofOpen_fiberParameter b le_rfl (CurveDivisor.mem_domain (CurveDivisor.point b) b)]
  exact he v

/-- Specialization of the first direct image at any point computes
the cohomology of the Cartier fiber with its given multiplicities. -/
def firstImageBaseChange (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
    (d : finrank ℂ E = 2) :
    moduleFiber (holomorphicFirstDirectImage hp) b ≃ₗ[ℂ]
      moduleCohomology (divisorStructureModule (fiberDivisorSection hp b)) 1 :=
  (Submodule.quotEquivOfEq _ _ (ker_firstImageFiberRestriction hp b hpr hc).symm).trans
    ((firstImageFiberRestriction hp b).quotKerEquivOfSurjective
      (surjective_firstImageFiberRestriction hp b hpr hc d))

include hpr hc d in
theorem firstImageBaseChange_apply (v : moduleStalk (holomorphicFirstDirectImage hp) b) :
    firstImageBaseChange hp b hpr hc d (moduleFiberMap _ b v) =
      firstImageFiberRestriction hp b v := rfl

variable [CompactSpace X] [CompactSpace B] [ConnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (c : B) (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

include hc in
theorem finrank_moduleFiber_holomorphicFirstDirectImage :
    finrank ℂ (moduleFiber (holomorphicFirstDirectImage hp) b) =
      (regularFiberAtlas e hp c hd).genus := by
  have hdim : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  exact (firstImageBaseChange hp b hp.continuous.isProperMap hc hdim).finrank_eq.trans
    (finrank_divisorStructure_fiber_eq_genus hp c hc e hd b)

end ComplexGeometry
