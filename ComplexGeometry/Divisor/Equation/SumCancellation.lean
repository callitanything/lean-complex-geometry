module

import ComplexGeometry.Divisor.Equation.PowerDivisibility
public import ComplexGeometry.LineBundle.Morphism.Divisibility
import ComplexGeometry.Divisor.Equation.CoprimeDivisors
import ComplexGeometry.Surface.Intersection.Local.LengthAdditivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Divisibility of sums and cancellation away from a divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {ι κ ν : Type*} {P : LineCocycle E X ι} {L : LineCocycle E X κ} {A : LineCocycle E X ν}
  {s : P.sections} {v w : L.sections}

theorem DividesSection.sub (hv : DividesSection s v) (hw : DividesSection s w) :
    DividesSection s (v - w) := by
  obtain ⟨a,rfl⟩ := hv
  obtain ⟨b,rfl⟩ := hw
  refine ⟨a - b,Subtype.ext (funext fun x ↦ ?_)⟩
  exact sub_mul _ _ _

theorem dividesSection_sum {I : Type*} [Fintype I] {u : I → L.sections}
    (h : ∀ i, DividesSection s (u i)) : DividesSection s (∑ i, u i) := by
  choose a ha using h
  refine ⟨∑ i, a i,?_⟩
  simp_rw [← ha]
  apply Subtype.ext
  funext x
  simp only [Hom.mapSections_apply,Submodule.coe_sum,Finset.sum_apply,Finset.sum_mul]

theorem DividesSection.of_tensor_away [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    (hd : Dense {x | s.val x ≠ 0}) {u : A.sections}
    (hu : ∀ x, s.val x = 0 → u.val x ≠ 0)
    (h : DividesSection s (A.tensorSections L u v)) :
    DividesSection s v := by
  apply (dividesSection_iff_dvd_sectionGerm hd).mpr
  intro x
  by_cases hs : s.val x = 0
  · have ht := h.dvd_sectionGerm x
    rw [sectionGerm_tensorSections] at ht
    have hi := (holomorphicGerms.isUnit_iff (sectionGerm u x)).mpr
      ((value_sectionGerm u x).trans_ne (hu x hs))
    exact (hi.dvd_mul_left).mp ht
  · exact ((holomorphicGerms.isUnit_iff (sectionGerm s x)).mpr
      ((value_sectionGerm s x).trans_ne hs)).dvd

end ComplexGeometry.LineCocycle
