module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.Intersection
import ComplexGeometry.Surface.Divisor.Component.WeightDecrease
import ComplexGeometry.Surface.Divisor.Component.WeightedComponents
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# A numerically connected part of an effective divisor of square zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)

include D ha

/-- Choose a part with minimal total multiplicity among the nonempty
effective parts of nonnegative square. The section presentation keeps
the full divisor structure. -/
theorem exists_numericallyConnected_part (hz : ∃ x, s.val x = 0)
    (hsq : 0 ≤ L.intersectionNumber d L) :
    ∃ (μ : Type) (J : LineCocycle E X μ) (t : J.sections) (B : IsCompactDivisor t),
      DividesSection t s ∧ B.IsNumericallyConnected d ∧ J.intersectionNumber d J = 0 := by
  classical
  let := D.finite.fintype
  let P (n : ℕ) := ∃ (μ : Type) (J : LineCocycle E X μ) (t : J.sections),
    DividesSection t s ∧ (∃ x, t.val x = 0) ∧ 0 ≤ J.intersectionNumber d J ∧
    ∑ j, D.weightOn j t = n
  have hp : ∃ n, P n := by
    obtain ⟨e,he⟩ := D.presents
    refine ⟨_,_,_,D.weighted D.weight,⟨e.hom,he⟩,?_,?_,rfl⟩
    · obtain ⟨x,hx⟩ := hz
      rw [← he,Iso.sectionsEquiv_apply] at hx
      exact ⟨x,(mul_eq_zero.mp hx).resolve_left (e.ne_zero x)⟩
    · rwa [e.intersectionNumber_left,e.intersectionNumber_right]
  obtain ⟨μ,J,t,ht,hz',hJ,hmin⟩ := Nat.find_spec hp
  have hsub : {x | t.val x = 0} ⊆ {x | s.val x = 0} :=
    fun _ hx ↦ zero_of_dividesSection ht hx
  let B := D.of_subset hsub
  have ht' : t ≠ 0 := by
    obtain ⟨x,hx⟩ := B.dense.nonempty
    exact fun h ↦ hx (congrFun (congrArg Subtype.val h) x)
  have htriv {ν : Type} (K : LineCocycle E X ν) :=
    intersectionNumber_eq_zero_of_algebraicDimension_zero d ha ht' hJ K
  refine ⟨μ,J,t,B,ht,?_,htriv J⟩
  rw [IsNumericallyConnected,B.isMConnected_iff_intersectionNumber]
  refine ⟨hz',?_⟩
  intro ν K a f he ha' hf
  rw [intersectionNumber_homLine_right,htriv K]
  by_contra! hn
  have hK : 0 ≤ K.intersectionNumber d K := by omega
  have hlt := D.sum_weightOn_lt_of_factor hsub he hf
  rw [hmin] at hlt
  exact Nat.find_min hp hlt ⟨ν,K,a,(show DividesSection a t from ⟨f,he⟩).trans ht,
    ha',hK,rfl⟩

end ComplexGeometry.LineCocycle.IsCompactDivisor
