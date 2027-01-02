module

import ComplexGeometry.Fibration.Period.Frame.NormalizedRegularPeriods
import ComplexGeometry.Fibration.Period.Frame.ConstantPeriodFrame
import ComplexGeometry.Fibration.Parallel.RegularRationalSections
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap
import ComplexGeometry.Manifold.Chart.ChartCovers
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# A complementary integral section with a constant period ratio on a compact base
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  (e : E ≃ₗ[ℂ] F × ℂ) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p)
  {U : Opens B}
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

variable (hc : ∀ b : U, IsPreconnected (p ⁻¹' {b.val}))

variable [CompactSpace B] [PreconnectedSpace B] (hsurj : Surjective p)
  (hu : (U : Set B) ∈ codiscrete B)

include e hd hc hsurj hu

variable {s : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U}
  (hprim : IsPrimitiveIntegralSection (⟨p, hp.continuous⟩ : C(X, B)) hpr s)
  (hframe : HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp) (localIntegralToHolomorphic hp U s))

include hprim hframe

theorem exists_constantPeriod_of_primitive_regular (a : U) :
    ∃ (τ : ℂ) (_ : 0 < τ.im) (t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U),
      IsIntegralFrame (⟨p, hp.continuous⟩ : C(X, B)) hpr s t ∧
      (show HolomorphicFunction ℂ U from ⟨fun _ ↦ τ, contMDiff_const⟩) •
        localIntegralToHolomorphic hp U s = localIntegralToHolomorphic hp U t := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let : StronglyLocallyContractibleSpace X := stronglyLocallyContractible_of_real_model E X
  let : SigmaCompactSpace X := sigmaCompactSpace_of_properMap hpr
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  let : SecondCountableTopology B := ChartedSpace.secondCountable_of_sigmaCompact ℂ B
  have hprod := hasProductBasis_regularValues hp hpr hsurj hd
  obtain ⟨P, hP, hrel⟩ := exists_normalizedPeriods_of_regular e hp hpr hd hc hprim hframe
  obtain ⟨τ, hτ, t, ht, hperiod⟩ := hP.exists_frame hprod hu a
  have heq : P.period le_rfl t = (⟨fun _ ↦ τ, contMDiff_const⟩ : HolomorphicFunction ℂ U) := by
    ext b
    exact hperiod b
  refine ⟨τ, hτ, t, ht, ?_⟩
  simpa only [heq, localIntegralToHolomorphic_restrict, HolomorphicModule.restrict_self] using hrel le_rfl t

end ComplexGeometry
