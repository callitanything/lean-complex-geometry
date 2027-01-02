module

import ComplexGeometry.Surface.Fibration.Period.FiniteImage
import ComplexGeometry.Topology.FiberBundle.Transport.TrivialReturn
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.PicardGroup

/-!
# A common multiple of all periods for a family of compact curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module RationalCohomology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [PreconnectedSpace X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  (d : finrank ℂ E = 2)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  [SecondCountableTopology X] [SecondCountableTopology B] [Nontrivial B]
  {F : Type} [TopologicalSpace F]
  {u : ℂ → B} (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u)
  (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  (he : Continuous fun v : ℂ × F ↦ (e v.1 v.2).val)

include hp hpr d hd hc hu he in
/-- On pulling back along multiplication by a common positive integer,
all periods act trivially in degree one. The initial marking can be any
homeomorphism from the compact model to the initial fiber. -/
theorem exists_multiple_regular_fiber_returns :
    ∃ m : ℕ, 0 < m ∧ ∀ w : ℂ, Periodic u w →
      ∀ g : C(F, ↥(p ⁻¹' {u 0})), (∀ x, (g x).val = (e (m * w) x).val) →
        pullback g 1 = pullback (e 0).toContinuousMap 1 := by
  let a := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  let : CompactSpace ↥(p ⁻¹' {u 0}) := isCompact_iff_compactSpace.mp
    (hpr.isCompact_preimage isCompact_singleton)
  let : CompactSpace F := (e 0).symm.compactSpace
  exact exists_multiple_pullback_return e he 1
    (finite_range_markingReturn hp hpr a hd hc hu e he)

end ComplexGeometry
