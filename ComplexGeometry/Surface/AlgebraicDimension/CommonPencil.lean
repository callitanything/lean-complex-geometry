module

import ComplexGeometry.Surface.AlgebraicDimension.ProperPencil
import ComplexGeometry.LineBundle.Meromorphic.CommonDenominator
import ComplexGeometry.Divisor.Equation.CoprimeDivisors
public import ComplexGeometry.Divisor.Weight.WeightedTensor
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
import ComplexGeometry.LineBundle.Meromorphic.ReducedPencil
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Clearing a finite family by a denominator in a moving system
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {I : Type*} [Fintype I]

/-- Outside the union of the original base loci, a product of suitable
choices from the pencils generates the tensor line at the given point. -/
theorem exists_complement_to_weighted_denominator (d : finrank ℂ E = 2)
    (A : I → LineCocycle E M M) (p q : ∀ i, (A i).sections)
    (hq : ∀ i, Dense {x | (q i).val x ≠ 0})
    (hrel : ∀ i x, IsRelPrime (sectionGerm (p i) x) (sectionGerm (q i) x)) :
    ∃ v : (weightedTensor A (fun _ ↦ 1)).sections,
      (commonZeros (weightedSection A q (fun _ ↦ 1)) v).Finite := by
  classical
  let m : I → ℕ := fun _ ↦ 1
  let L := weightedTensor A m
  let t := weightedSection A q m
  have ht : Dense {x | t.val x ≠ 0} := dense_weightedSection m hq
  let Z := ⋃ i, commonZeros (q i) (p i)
  have hZ : Z.Finite := finite_iUnion fun i ↦
    (IsCompactDivisor.of_dense (hq i)).finite_commonZeros_of_isRelPrime d
      (fun x ↦ (hrel i x).symm)
  have h (x) (hx : x ∉ Z) : ∃ w : L.sections, w.val x ≠ 0 := by
    have h' (i) : ∃ r : (A i).sections, r.val x ≠ 0 := by
      by_cases hi : (q i).val x = 0
      · exact ⟨p i, fun hz ↦ hx (mem_iUnion.mpr ⟨i, hi, hz⟩)⟩
      exact ⟨q i, hi⟩
    choose r hr using h'
    exact ⟨weightedSection A r m, Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hr i)⟩
  exact (IsCompactDivisor.of_dense ht).exists_finite_commonZeros_of_generated d hZ h

theorem exists_common_denominator_finite (d : finrank ℂ E = 2)
    (f : I → meromorphicFunctions E M) :
    ∃ (A : LineCocycle E M (I → M)) (t : A.sections) (ht : Dense {x | t.val x ≠ 0})
      (s : I → A.sections) (v : A.sections), (∀ i, meromorphicQuotient (s i) t ht = f i) ∧
      (commonZeros t v).Finite := by
  classical
  choose A p q hq hp hrel using fun i ↦ exists_reduced_sections (f i)
  let m : I → ℕ := fun _ ↦ 1
  let L := weightedTensor A m
  let t := weightedSection A q m
  have ht : Dense {x | t.val x ≠ 0} := dense_weightedSection m hq
  obtain ⟨v, hv⟩ := exists_complement_to_weighted_denominator d A p q hq hrel
  exact ⟨L, t, ht, fun i ↦ weightedSection A (update q i (p i)) m, v,
    fun i ↦ (meromorphicQuotient_weighted_update A q hq i (p i)).trans (hp i), hv⟩

end ComplexGeometry.LineCocycle
