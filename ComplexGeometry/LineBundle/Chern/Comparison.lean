module

public import ComplexGeometry.Topology.Cohomology.Integral.IntegralCohomology
public import ComplexGeometry.Topology.Homology.Singular.SingularPairing
public import ComplexGeometry.LineBundle.Chern.RationalChern
import ComplexGeometry.LineBundle.Chern.Operations

/-!
# The first Chern class in the coefficients used for Thom classes

Transport through the cochain comparison preserves pullbacks, tensor
products, rationalization and evaluation. Identifying this class with
the Euler class of the oriented real plane bundle requires a separate
geometric argument.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory ANNS.AlgebraicTopology Singular
open ANNS.Integral.SimplicialCochains

-- Use the same integral scalar action as the universal coefficient isomorphism.
attribute [local instance 2000] ModuleCat.instLinear

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
  (L : LineCocycle E M ι) (K : LineCocycle E M κ)

/-- The previously constructed first Chern class in categorical cohomology with lifted values. -/
abbrev firstChernLift : IntegralCohomology M 2 :=
  (integralCohomologyEquiv M 2).symm L.firstChern

/-- The cochain comparison sends the lifted first Chern class to the original class. -/
theorem integralCohomologyEquiv_firstChernLift :
    integralCohomologyEquiv M 2 L.firstChernLift = L.firstChern := by
  exact (integralCohomologyEquiv M 2).apply_symm_apply L.firstChern

/-- The lifted first Chern class vanishes exactly for continuously trivial lines. -/
theorem firstChernLift_eq_zero_iff :
    L.firstChernLift = 0 ↔ L.IsContinuouslyTrivial := by
  change (integralCohomologyEquiv M 2).symm L.firstChern = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff, L.firstChern_eq_zero_iff]

/-- The lifted first Chern class of a tensor product is the sum of the classes. -/
theorem firstChernLift_tensor :
    (L.tensor K).firstChernLift = L.firstChernLift + K.firstChernLift := by
  change (integralCohomologyEquiv M 2).symm (L.tensor K).firstChern = _
  rw [firstChern_tensor, map_add]

/-- Kronecker evaluation of the lifted class agrees with evaluation of the cochain class. -/
theorem kronecker_firstChernLift (z : IntegralHomology M 2) :
    (((TopCat.of M).singularKronecker ℤ 2 L.firstChernLift).hom z).down =
      evalSingular M ℤ 2 L.firstChern z := by
  simpa only [integralCohomologyEquiv_firstChernLift] using
    (eval_integralCohomologyEquiv 2 L.firstChernLift z).symm

/-- The rational first Chern class is obtained from the integral lift by changing coefficients. -/
theorem rationalFirstChern_eq_valueMap :
    L.rationalFirstChern =
      singularCohomologyEquiv M ℚ 2
        ((TopCat.of M).singularCohomologyValueMap (R := integerCoefficients) ℤ
          (ModuleCat.ofHom ((fromInteger ℚ 1).comp
            (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toLinearMap)) 2 L.firstChernLift) := by
  simpa only [rationalFirstChern, integralCohomologyEquiv_firstChernLift] using
    rationalize_integralCohomologyEquiv 2 L.firstChernLift

variable {F : Type*} {N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] [T2Space N] [ParacompactSpace N]
  {f : N → M} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f)

/-- The lifted first Chern class commutes with pullback. -/
theorem firstChernLift_pullback :
    (L.pullback hf).firstChernLift =
      TopCat.singularCohomologyMap (TopCat.ofHom (⟨f, hf.continuous⟩ : C(N, M))) 2 L.firstChernLift := by
  change (integralCohomologyEquiv N 2).symm (L.pullback hf).firstChern = _
  rw [firstChern_pullback]
  exact integralCohomologyEquiv_symm_pullback 2 ⟨f, hf.continuous⟩ L.firstChern

/-- Evaluation of a pulled-back first Chern class agrees with evaluation on the pushed-forward cycle. -/
theorem eval_firstChern_pullback (z : IntegralHomology N 2) :
    evalSingular N ℤ 2 (L.pullback hf).firstChern z =
      evalSingular M ℤ 2 L.firstChern (IntegralHomology.map (⟨f, hf.continuous⟩ : C(N, M)) 2 z) := by
  rw [firstChern_pullback]
  exact evalSingular_pullback ⟨f, hf.continuous⟩ L.firstChern z

end ComplexGeometry.LineCocycle
