module

import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageLine
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageRank
import ComplexGeometry.Surface.Fibration.Divisor.FiberGenus

/-!
# Arithmetic genus of every fiber of a proper surface fibration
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

open Module LineCocycle

include hpr hc d in
theorem arithmeticGenus_fiber_eq_of_proper (c : B) :
    arithmeticGenus (fiberDivisorSection hp b) = arithmeticGenus (fiberDivisorSection hp c) := by
  rw [arithmeticGenus_eq_finrank_fiber hp b hpr hc d,
    arithmeticGenus_eq_finrank_fiber hp c hpr hc d,
    finrank_divisorStructure_fiber_eq_of_proper hp b hpr hc d c]

variable [PreconnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hconn : IsConnected (p ⁻¹' {c}))

include hpr hconn

theorem arithmeticGenus_fiber_of_one_regularFiber :
    arithmeticGenus (fiberDivisorSection hp b) = ((regularFiberAtlas e hp c hd).genus : ℤ) := by
  have hdim : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have ha (y : B) := (isPathConnected_fiber_of_one_regularFiber hp hpr hd hconn y).isConnected
  rw [arithmeticGenus_eq_finrank_fiber hp b hpr ha hdim,
    finrank_divisorStructure_of_one_regularFiber hp hpr e c hd hconn b]

theorem genus_regularFiber_eq_of_proper
    (hb : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFiberAtlas e hp b hb).genus = (regularFiberAtlas e hp c hd).genus :=
  (finrank_divisorStructure_regular hp b e hb).symm.trans
    (finrank_divisorStructure_of_one_regularFiber hp hpr e c hd hconn b)

end ComplexGeometry
