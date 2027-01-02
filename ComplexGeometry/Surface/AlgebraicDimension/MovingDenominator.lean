module

import ComplexGeometry.Surface.AlgebraicDimension.FixedFactor
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
import ComplexGeometry.Surface.Intersection.NonnegativeSystems
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Divisor.Equation.CoprimeDivisors
import ComplexGeometry.Divisor.Equation.PowerDivisibility
import ComplexGeometry.LineBundle.Meromorphic.CommonDenominator
import ComplexGeometry.LineBundle.Meromorphic.GermProducts
import ComplexGeometry.LineBundle.Meromorphic.ReducedPencil
import ComplexGeometry.Surface.AlgebraicDimension.CommonPencil
import ComplexGeometry.Surface.Intersection.Local.RepeatedIntersection

/-!
# A positive moving divisor inside twice the original linear system
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {κ : Type*} {K : LineCocycle E M κ} {s : L.sections} {t : K.sections}
  {S : Set M} {d : finrank ℂ E = 2}
variable (d : finrank ℂ E = 2)

theorem exists_pencil_factor (hs : Dense {x | s.val x ≠ 0}) (u : L.sections) :
    ∃ (A : LineCocycle E M M) (p q : A.sections) (b : A.Hom L),
      b.mapSections q = s ∧ b.mapSections p = u ∧ Dense {x | b.val x ≠ 0} ∧
      Dense {x | q.val x ≠ 0} ∧ (commonZeros q p).Finite ∧ A.IsNefOnCurves d := by
  obtain ⟨A, p, q, hq, he, hr⟩ := exists_reduced_sections (meromorphicQuotient u s hs)
  obtain ⟨b, h₁, h₂, hb⟩ := exists_fixed_factor hq hs hr he
  have hf := (IsCompactDivisor.of_dense hq).finite_commonZeros_of_isRelPrime d
    (fun x ↦ (hr x).symm)
  exact ⟨A, p, q, b, h₁, h₂, hb, hq, hf, isNefOnCurves_of_pencil d hf⟩

/-- The two reduced denominators need not have disjoint supports. Each
is removed from its own copy of the original denominator. -/
theorem exists_positive_moving_divisor (hs : Dense {x | s.val x ≠ 0})
    (u : Fin 2 → L.sections)
    (h : AlgebraicIndependent ℂ (fun i ↦ meromorphicQuotient (u i) s hs)) :
    ∃ (A : LineCocycle E M (Fin 2 → M)) (w : A.sections),
      Dense {x | w.val x ≠ 0} ∧ DividesSection w (L.powSection s 2) ∧
      A.IsNefOnCurves d ∧ 0 < A.intersectionNumber d A := by
  classical
  let f (i) := meromorphicQuotient (u i) s hs
  choose A p q hq hp hrel using fun i ↦ exists_reduced_sections (f i)
  obtain ⟨v, hv⟩ := exists_complement_to_weighted_denominator d A p q hq hrel
  let m : Fin 2 → ℕ := fun _ ↦ 1
  let w := weightedSection A q m
  have hw : Dense {x | w.val x ≠ 0} := dense_weightedSection m hq
  have he := positive_square_of_two_ratios d hw hv (fun i ↦ weightedSection A (update q i (p i)) m)
    (f := f) (fun i ↦ (meromorphicQuotient_weighted_update A q hq i (p i)).trans (hp i)) h
  refine ⟨weightedTensor A m, w, hw, ?_, isNefOnCurves_of_pencil d hv, he.2.1⟩
  have hd (i) : DividesSection (q i) s :=
    dividesSection_of_reduced_quotient (hq i) hs (hrel i) (hp i)
  apply (dividesSection_iff_dvd_sectionGerm hw).mpr
  intro x
  unfold w
  rw [sectionGerm_weightedSection, sectionGerm_powSection, Fin.prod_univ_two, sq]
  simp only [m, pow_one]
  exact mul_dvd_mul ((hd 0).dvd_sectionGerm x) ((hd 1).dvd_sectionGerm x)

end ComplexGeometry.LineCocycle
