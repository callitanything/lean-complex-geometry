module

import ComplexGeometry.Surface.Fibration.Period.FiniteReturns
public import ComplexGeometry.Topology.FiberBundle.Transport.FiberMotion
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Finite periods of a continuous motion in a holomorphic submersion
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [PreconnectedSpace X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [CompactSpace B] [Nontrivial B]
  {p : X → B} {u : ℂ → B} {F : Type} [TopologicalSpace F]

theorem FiberMotion.hasFinitePeriods_of_submersion (T : FiberMotion p u F)
    (d : finrank ℂ E = 2) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : ∀ b, IsConnected (p ⁻¹' {b}))
    (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u)
    (hret : ∀ w : ℂ, u w = u 0 → ∀ z, u (z + w) = u z) :
    T.HasFinitePeriods := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  let : SecondCountableTopology B := ChartedSpace.secondCountable_of_sigmaCompact ℂ B
  let e (z : ℂ) : F ≃ₜ ↥(p ⁻¹' {u z}) := (T.iso z).homeomorph _
  have he : Continuous fun v : ℂ × F ↦ (e v.1 v.2).val := T.toContinuousMap.continuous
  obtain ⟨n,hn,h⟩ := exists_multiple_regular_fiber_returns hp hp.continuous.isProperMap d hd hc hu e he
  exact ⟨n,hn,fun w hw hw' ↦ h w (hret w hw) (T.atReturn (n*w) hw') (fun _ ↦ rfl)⟩

end ComplexGeometry
