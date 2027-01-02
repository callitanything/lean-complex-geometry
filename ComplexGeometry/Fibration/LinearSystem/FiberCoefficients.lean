module

import ComplexGeometry.Divisor.Equation.SumCancellation
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Divisor.Weight.WeightedDivisibility
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Testing linear combinations on a full fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T1Space B] [ConnectedSpace B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  {ι κ I : Type*} [Fintype I] {L : LineCocycle E X ι} {A : LineCocycle ℂ B κ}
  {s : I → L.sections} (hi : LinearIndependent ℂ s)

include hs hi in
omit [T1Space B] in
/-- Specializing a relation to a fiber tests divisibility by its full
equation, even when the reduced fiber has a different ideal. -/
theorem coefficients_zero_of_fiber (b : B)
    (h : ∀ u : L.sections, DividesSection (fiberDivisorSection hp b) u → u = 0)
    {w : I → A.sections}
    (hw : DividesSection (fiberDivisorSection hp b)
      (∑ i, (A.pullback hp).tensorSections L (A.pullbackSections hp (w i)) (s i))) :
    ∀ i, (w i).val b = 0 := by
  intro j
  by_contra hj
  let c (i : I) := (w i).val b / (w j).val b
  let u := ∑ i, c i • s i
  let W := A.pullbackSections hp (w j)
  have hw' : DividesSection (fiberDivisorSection hp b)
      (∑ i, (A.pullback hp).tensorSections L
        (A.pullbackSections hp (w i - c i • w j)) (s i)) := by
    apply dividesSection_sum
    intro i
    have hi' : DividesSection (canonicalSection (point b) (point_nonneg b)) (w i - c i • w j) :=
      ((isPointSection b).dividesSection_iff _).mpr (sub_eq_zero.mpr (div_mul_cancel₀ _ hj).symm)
    exact (hi'.pullback hp).trans (dividesSection_tensorSections _ _)
  have he := hw.sub hw'
  have hv : DividesSection (fiberDivisorSection hp b) ((A.pullback hp).tensorSections L W u) := by
    convert he using 1
    rw [← Finset.sum_sub_distrib]
    unfold u W
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [map_sub,map_smul,LinearMap.sub_apply,
      sub_sub_cancel,LinearMap.smul_apply]
  obtain ⟨z,hz⟩ := exists_ne b
  obtain ⟨x,rfl⟩ := hs z
  have hd := dense_fiberDivisorSection hp b ⟨x,hz⟩
  have hu := h u (hv.of_tensor_away hd (fun y hy ↦ by
    rw [fiberDivisorSection_zero_iff] at hy
    simpa only [W,pullbackSections_apply,hy] using hj))
  have hn := (Fintype.linearIndependent_iff (R := ℂ) (v := s)).mp hi c hu j
  exact one_ne_zero ((div_self hj).symm.trans hn)

end ComplexGeometry.LineCocycle
