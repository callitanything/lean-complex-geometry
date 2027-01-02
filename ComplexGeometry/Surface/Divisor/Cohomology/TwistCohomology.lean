module

import ComplexGeometry.Sheaf.Cohomology.Euler.ThreeTerms
import ComplexGeometry.Surface.Divisor.Cohomology.CompactRiemannRoch
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Surface.Divisor.Cohomology.CompactDivisorCohomology

/-!
# Comparing the first three dimensions after twisting by an effective divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {A : LineCocycle E X ν} {s : L.sections}
  (d : finrank ℂ E = 2)
  (hs : Dense {x | s.val x ≠ 0})

include d hs

/-- An exact comparison without a vanishing theorem for higher degrees
on the ambient surface. -/
theorem three_terms_sub_divisor (K : LineCocycle E X κ) :
    moduleIndex01 K.moduleSheaf + (finrank ℂ (K.cohomology 2) : ℤ) =
      moduleIndex01 (L.homLine K).moduleSheaf +
        (finrank ℂ ((L.homLine K).cohomology 2) : ℤ) +
          (K.intersectionNumber d L + 1 - arithmeticGenus s) := by
  have D := IsCompactDivisor.of_dense hs
  have h := moduleIndex01_add_finrank_two (shortExact_divisorSequence K hs)
    (L.homLine K).finiteDimensional_cohomology K.finiteDimensional_cohomology
    (D.finiteDimensional_cohomology d K) (D.subsingleton_cohomology d K 2 le_rfl)
  have he : moduleIndex01 (divisorModule s K) = K.intersectionNumber d L + 1 - arithmeticGenus s :=
    (D.riemannRoch d K).trans (by rw [D.degree_eq_intersectionNumber])
  rw [← he]
  exact h

theorem three_terms_tensor_section (K : LineCocycle E X κ) :
    moduleIndex01 (K.tensor L).moduleSheaf + (finrank ℂ ((K.tensor L).cohomology 2) : ℤ) =
      moduleIndex01 K.moduleSheaf + (finrank ℂ (K.cohomology 2) : ℤ) +
        ((K.tensor L).intersectionNumber d L + 1 - arithmeticGenus s) := by
  have e : (L.homLine (K.tensor L)).picardClass = K.picardClass := by
    simp [homLine,picardClass_tensor,picardClass_dual,mul_left_comm,mul_comm]
  obtain ⟨i⟩ := (picardClass_eq_iff _ _).mp e
  rw [three_terms_sub_divisor d hs, moduleIndex01_eq_of_iso i.moduleIso,
    (moduleCohomologyEquiv 2 i.moduleIso).finrank_eq]

theorem surjective_twist_cohomology_two (K : LineCocycle E X κ) :
    Surjective (moduleCohomologyMap 2 (contractSection s K).moduleMap) := by
  have D := IsCompactDivisor.of_dense hs
  intro y
  exact (moduleCohomologyMap_exact (shortExact_divisorSequence K hs) 2 y).mp
    ((D.subsingleton_cohomology d K 2 le_rfl).elim _ _)

/-- Adding an effective divisor preserves vanishing of the second
cohomology. The target line can be specified by its Picard class. -/
theorem subsingleton_cohomology_two_of_twist (he : L.picardClass * K.picardClass = A.picardClass)
    (h : Subsingleton (K.cohomology 2)) : Subsingleton (A.cohomology 2) := by
  obtain ⟨e⟩ := ((L.tensor K).picardClass_eq_iff A).mp ((L.picardClass_tensor _).trans he)
  have h' : Subsingleton ((L.homLine A).cohomology 2) :=
    (moduleCohomologyEquiv 2 e.toHomLine.moduleIso).toEquiv.subsingleton_congr.mp h
  exact (surjective_twist_cohomology_two d hs A).subsingleton

end ComplexGeometry.LineCocycle
