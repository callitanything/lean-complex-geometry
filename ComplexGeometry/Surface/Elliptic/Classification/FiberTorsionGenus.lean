module

import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
import ComplexGeometry.Surface.Fibration.Divisor.ProperFiberGenus
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology

/-!
# Genus of a connected fiber for a surface of finite canonical order
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]

theorem LineCocycle.IsCompactDivisor.degree_eq_zero_of_torsion
    {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
    {s : L.sections} (D : IsCompactDivisor s) (d : finrank ℂ E = 2) (h : K.IsTorsion) :
    D.degree d K = 0 := by
  obtain ⟨n,hn,ht⟩ := h
  have hz := D.degree_eq_zero_of_trivial d ht
  rw [D.degree_power] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn.ne')


variable [CompactSpace X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (ho : 0 < canonicalOrder E X) (hc : ∀ y, IsConnected (p ⁻¹' {y}))

include ho hc

theorem arithmeticGenus_fiber_eq_one_of_canonicalOrder_pos (d : finrank ℂ E = 2) (b : B) :
    arithmeticGenus (fiberDivisorSection hp b) = 1 := by
  have D := isCompactDivisor_of_connected_fibers hp b hp.continuous.isProperMap hc
  have he := D.fiber_arithmeticGenus hp b d
  rw [D.degree_eq_zero_of_torsion d ((isTorsion_canonicalLine_iff E X).mpr ho)] at he
  omega

theorem genus_regularFiber_eq_one_of_canonicalOrder_pos [PreconnectedSpace B]
    (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFiberAtlas e hp b hd).genus = 1 := by
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have he := arithmeticGenus_fiber_eq_one_of_canonicalOrder_pos hp ho hc d b
  rw [arithmeticGenus_fiber_of_one_regularFiber hp b hp.continuous.isProperMap e b hd (hc b)] at he
  omega

end ComplexGeometry
