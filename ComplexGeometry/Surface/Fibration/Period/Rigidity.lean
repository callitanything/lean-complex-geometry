module

import ComplexGeometry.Surface.Fibration.Period.Equations
import ComplexGeometry.Curve.Period.MarkedRigidity
public import ComplexGeometry.Sheaf.Period.Variation.FiberRelations
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.PicardGroup

/-!
# Constancy of marked period relations under holomorphic base change from the plane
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
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  (a : E ≃ₗ[ℂ] ℂ × ℂ)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  [SecondCountableTopology X] [SecondCountableTopology B] [Nontrivial B]
  {F I : Type} [TopologicalSpace F] [Fintype I]
  {u : ℂ → B} (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u)
  (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  (he : Continuous fun v : ℂ × F ↦ (e v.1 v.2).val)
  (x : Basis I ℚ (RationalCohomology F 1))

include hc hu he in
/-- For a continuous marking over the complex plane the subspace of
relations is independent of the parameter. The markings need not
respect the complex structures on the fibers. -/
theorem fiberPeriodRelations_eq (t s : ℂ) :
    fiberPeriodRelations hp hpr a (u t) (fun y _ ↦ hd y) (e t) x =
    fiberPeriodRelations hp hpr a (u s) (fun y _ ↦ hd y) (e s) x := by
  let Y (z : ℂ) := ↥(p ⁻¹' {u z})
  let A (z : ℂ) := regularFiberAtlas a hp (u z) (fun y _ ↦ hd y)
  let : ∀ z, ChartedSpace ℂ (Y z) := fun z ↦ (A z).chartedSpace
  let : ∀ z, IsManifold 𝓘(ℂ) ∞ (Y z) := fun z ↦ (A z).isManifold
  let : ∀ z, CompactSpace (Y z) := fun z ↦ isCompact_iff_compactSpace.mp
    (hpr.isCompact_preimage isCompact_singleton)
  let : ∀ z, ConnectedSpace (Y z) := fun z ↦ isConnected_iff_connectedSpace.mp (hc (u z))
  exact (hasEquations_fiberPeriodRelations hp hpr a hd hc hu e he x).eq_of_marked_curves
    (Y := Y) (fun z ↦ (e z).symm) x.linearIndependent (fun _ _ h ↦ h) t s

end ComplexGeometry
