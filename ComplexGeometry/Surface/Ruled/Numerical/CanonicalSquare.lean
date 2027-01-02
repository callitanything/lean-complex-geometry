module

import ComplexGeometry.Surface.Ruled.Numerical.FiberPullback
import ComplexGeometry.Surface.Ruled.Numerical.StructureEuler
import ComplexGeometry.Surface.AlgebraicDimension.RiemannRoch
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.FiberBundle.Basic
import ComplexGeometry.Surface.Classification.Table.RulingDimension
import ComplexGeometry.Surface.Ruled.Rational.FiberNumbers
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# The square of the canonical line on a ruling
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsHolomorphicFiberBundle

open Module LineCocycle CurveDivisor

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

/-- The inverse of a line of fiber degree one is acyclic. Its surface
Riemann–Roch identity therefore determines the adjunction expression. -/
theorem adjunction_of_sphere_degree_one
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) {ι : Type*} (L : LineCocycle E X ι)
    (hd : ((line (point b)).pullback h.1).intersectionNumber d L = 1) :
    L.intersectionNumber d L + (canonicalLine E X).intersectionNumber d L =
      2 * (curveGenus B : ℤ) - 2 := by
  have he := h.euler_zero_of_sphere_degree_neg_one d b (L.power (-1))
    (by rw [intersectionNumber_power_right,hd,mul_one])
  have hr := surfaceRiemannRoch_of_algebraicDimension_two d
    (h.algebraicDimension_eq_two_of_sphere d) (L.power (-1))
  rw [he,h.structureEulerChar_of_sphere d,intersectionNumber_power_left,
    intersectionNumber_power_right,intersectionNumber_power_right] at hr
  omega

theorem canonicalSquare_of_sphere
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2) :
    canonicalSquare X d = 8 * (1 - (curveGenus B : ℤ)) := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  obtain ⟨A,ha⟩ := h.exists_line_of_sphere_degree_one d b
  have hj := h.adjunction_of_sphere_degree_one d b A ha
  have hk := (h.sphere_fiber_numbers d b).2.2.2
  have hz : ((line (point b)).pullback h.1).intersectionNumber d
      ((canonicalLine E X).tensor (A.power 2)) = 0 := by
    rw [intersectionNumber_tensor_right,intersectionNumber_power_right,ha,
      intersectionNumber_comm d _ (canonicalLine E X),hk]
    norm_num
  have he := h.self_zero_of_sphere_degree_zero d b hz
  simp only [intersectionNumber_tensor_left,intersectionNumber_tensor_right,
    intersectionNumber_power_left,intersectionNumber_power_right,
    intersectionNumber_comm d A (canonicalLine E X)] at he
  rw [canonicalSquare_eq_intersectionNumber]
  omega

end ComplexGeometry.IsHolomorphicFiberBundle
