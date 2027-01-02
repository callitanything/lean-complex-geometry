module

import ComplexGeometry.Surface.AlgebraicDimension.FiberProportionality
import ComplexGeometry.Surface.AlgebraicDimension.PencilIntersection
import ComplexGeometry.Surface.Fibration.Divisor.ProperFiberGenus
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Fibration.BaseChange.FiberFirstCohomology
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Fibration.Connected.GeneralFibers
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection

/-!
# Genus of the fibers on a surface of algebraic dimension at most one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (ha : algebraicDimension E X ≤ 1)

variable (hc : ∀ y, IsConnected (p ⁻¹' {y})) (d : finrank ℂ E = 2)

include d hc ha

/-- The entire fiber divisor is numerically trivial, including its
multiplicities. Its reduced components need not be numerically trivial. -/
theorem degree_fiber_eq_zero_of_algebraicDimension_le_one {κ : Type*} (K : LineCocycle E X κ) :
    (isCompactDivisor_of_connected_fibers hp b hp.continuous.isProperMap hc).degree d K = 0 := by
  have D := isCompactDivisor_of_connected_fibers hp b hp.continuous.isProperMap hc
  let := infinite_curve B
  obtain ⟨c,hc'⟩ := exists_ne b
  obtain ⟨x,hx⟩ := (hc c).nonempty
  have he := D.fiber_self_intersection hp b d
  rw [D.degree_eq_intersectionNumber] at he ⊢
  refine D.intersectionNumber_eq_zero_of_proportional d ?_ he.ge K
  intro j μ M w hw r
  exact proportional_on_fiber_of_algebraicDimension_le_one hp b ha
    ⟨x,(show p x = c from hx).trans_ne hc'⟩ (IsCompactDivisor.irreducible j)
    (fun y hy ↦ (fiberDivisorSection_zero_iff hp b y).mp (IsCompactDivisor.component_zero j hy))
    hw r

theorem arithmeticGenus_fiber_eq_one_of_algebraicDimension_le_one :
    arithmeticGenus (fiberDivisorSection hp b) = 1 := by
  have D := isCompactDivisor_of_connected_fibers hp b hp.continuous.isProperMap hc
  have he := D.fiber_arithmeticGenus hp b d
  rw [degree_fiber_eq_zero_of_algebraicDimension_le_one hp b ha hc d] at he
  omega

omit d in
theorem genus_regularFiber_eq_one_of_algebraicDimension_le_one
    (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFiberAtlas e hp b hd).genus = 1 := by
  have hdim : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have he := arithmeticGenus_fiber_eq_one_of_algebraicDimension_le_one hp b ha hc hdim
  rw [arithmeticGenus_fiber_of_one_regularFiber hp b hp.continuous.isProperMap e b hd (hc b)] at he
  omega

end ComplexGeometry
