module

import ComplexGeometry.Surface.Divisor.Component.SupportedPairing
import ComplexGeometry.Surface.Divisor.Component.WeightDecrease
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Surface.Fibration.Divisor.RelativeCanonicalDegree
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# A numerically connected part supported in the radical
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]
  {ι : Type} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2)
  (h₀ : ∀ i, (D.componentDivisor i).degree d L = 0)

include h₀

/-- The divisor may have disconnected support. Select a nonempty
square-zero subdivisor of smallest total multiplicity. -/
theorem exists_numericallyConnected_isotropic_part (hz : ∃ x, s.val x = 0) :
    ∃ (μ : Type) (J : LineCocycle E X μ) (t : J.sections) (B : IsCompactDivisor t),
      DividesSection t s ∧ B.IsNumericallyConnected d ∧ J.intersectionNumber d J = 0 := by
  classical
  let := D.finite.fintype
  let P (n : ℕ) := ∃ (μ : Type) (J : LineCocycle E X μ) (t : J.sections),
    DividesSection t s ∧ (∃ x, t.val x = 0) ∧ J.intersectionNumber d J = 0 ∧
    ∑ j, D.weightOn j t = n
  have hp : ∃ n, P n := by
    refine ⟨_,ι,L,s,DividesSection.refl s,hz,?_,rfl⟩
    rw [← D.degree_eq_intersectionNumber, D.degree_eq_sum_component]
    simp only [h₀,mul_zero,Finset.sum_const_zero]
  obtain ⟨μ,J,t,ht,htz,hJ,hmin⟩ := Nat.find_spec hp
  have hsub : {x | t.val x = 0} ⊆ {x | s.val x = 0} :=
    fun _ hx ↦ zero_of_dividesSection ht hx
  let B := D.of_subset hsub
  refine ⟨μ,J,t,B,ht,?_,hJ⟩
  rw [IsNumericallyConnected,B.isMConnected_iff_intersectionNumber]
  refine ⟨htz,?_⟩
  intro ν R a f he ha hf
  have hd : DividesSection a s := (show DividesSection a t from ⟨f,he⟩).trans ht
  have hr : {x | a.val x = 0} ⊆ {x | s.val x = 0} :=
    fun _ hx ↦ zero_of_dividesSection hd hx
  have ho := D.orthogonal_of_supported_of_square_zero d hsub hr h₀ hJ
  rw [intersectionNumber_homLine_right,intersectionNumber_comm d R J,ho]
  have hn := D.square_nonpos_of_supported d hr h₀
  by_contra! h
  have hlt := D.sum_weightOn_lt_of_factor hsub he hf
  rw [hmin] at hlt
  exact Nat.find_min hp hlt ⟨ν,R,a,hd,ha,by omega,rfl⟩

end ComplexGeometry.LineCocycle.IsCompactDivisor
