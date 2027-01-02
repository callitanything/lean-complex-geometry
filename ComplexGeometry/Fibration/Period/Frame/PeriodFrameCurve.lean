module

import ComplexGeometry.Sheaf.Period.Primitive.PrimitivePeriodFrame
import ComplexGeometry.Sheaf.Period.Primitive.PrimitiveHolomorphicFrame
import ComplexGeometry.Fibration.Plane.PuncturePaths
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.Chart.ChartCovers

/-!
# Trivializing the integral local system using one holomorphic generator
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

/-- The regular open may omit further points as long as the complement is
closed and discrete. Only one fiber needs a Betti number calculation. -/
theorem exists_constantPeriodFrame_curve (a : U)
    (ha : bettiNumber ↥(p ⁻¹' {a.val}) 1 = 2)
    {z : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U}
    (hz : HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp) (localIntegralToHolomorphic hp U z)) :
    ∃ (n : ℕ) (_ : 0 < n) (τ : ℂ) (_ : 0 < τ.im)
      (s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U),
      n • s = z ∧ IsIntegralFrame (⟨p, hp.continuous⟩ : C(X, B)) hpr s t ∧
      (show HolomorphicFunction ℂ U from ⟨fun _ ↦ τ, contMDiff_const⟩) •
        localIntegralToHolomorphic hp U s = localIntegralToHolomorphic hp U t := by
  let : SigmaCompactSpace X := sigmaCompactSpace_of_properMap hpr
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  let : SecondCountableTopology B := ChartedSpace.secondCountable_of_sigmaCompact ℂ B
  let : PathConnectedSpace U := pathConnectedSpace_open_of_discrete_compl
    (mem_codiscrete'.mp hu).2 ⟨a.val, a.property⟩
  obtain ⟨n, hn, s, he, hprim, hframe⟩ :=
    exists_primitive_of_frame_regular e hp hpr hsurj hd a ha hz
  obtain ⟨τ, hτ, t, ht, hperiod⟩ :=
    exists_constantPeriod_of_primitive_regular e hp hpr hd hc hsurj hu hprim hframe a
  exact ⟨n, hn, τ, hτ, s, t, he, ht, hperiod⟩

end ComplexGeometry
