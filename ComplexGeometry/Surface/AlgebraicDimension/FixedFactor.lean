module

import ComplexGeometry.Divisor.Equation.PowerDivisibility
import ComplexGeometry.LineBundle.Meromorphic.CommonDenominator
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient
import ComplexGeometry.Divisor.Residual.CancelSectionGerm
import ComplexGeometry.Surface.Intersection.Local.LengthAdditivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The common factor removed from a pencil of sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open holomorphicGerms

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} {K : LineCocycle E M κ} {s : L.sections} {t : K.sections}

variable {u : L.sections} {v : K.sections}

theorem dividesSection_of_reduced_quotient (hs : Dense {x | s.val x ≠ 0})
    (ht : Dense {x | t.val x ≠ 0}) (hr : ∀ x, IsRelPrime (sectionGerm u x) (sectionGerm s x))
    (he : meromorphicQuotient u s hs = meromorphicQuotient v t ht) :
    DividesSection s t := by
  rw [dividesSection_iff_dvd_sectionGerm hs]
  intro x
  have hh := congrFun (congrArg Subtype.val he) x
  rw [meromorphicQuotient_apply, meromorphicQuotient_apply, div_eq_div_iff
    (toFraction_eq_zero_iff.not.mpr (sectionGerm_ne_zero_of_dense hs x))
    (toFraction_eq_zero_iff.not.mpr (sectionGerm_ne_zero_of_dense ht x)),
    ← map_mul, ← map_mul, injective_toFraction.eq_iff] at hh
  exact (hr x).symm.dvd_of_dvd_mul_left (hh.symm ▸ dvd_mul_left _ _)

theorem meromorphicQuotient_mapSections (u : L.sections) (b : L.Hom K)
    (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | (b.mapSections s).val x ≠ 0}) :
    meromorphicQuotient (b.mapSections u) (b.mapSections s) ht = meromorphicQuotient u s hs := by
  have hd := (dense_nonzero_factors (b := b) (a := s) rfl ht).2
  apply Subtype.ext
  funext x
  rw [meromorphicQuotient_apply, meromorphicQuotient_apply,
    sectionGerm_mapSections, sectionGerm_mapSections, map_mul, map_mul]
  exact mul_div_mul_right _ _ (toFraction_eq_zero_iff.not.mpr (sectionGerm_ne_zero_of_dense hd x))

/-- The same morphism takes both reduced terms to their original sections. -/
theorem exists_fixed_factor (hs : Dense {x | s.val x ≠ 0})
    (ht : Dense {x | t.val x ≠ 0}) (hr : ∀ x, IsRelPrime (sectionGerm u x) (sectionGerm s x))
    (he : meromorphicQuotient u s hs = meromorphicQuotient v t ht) :
    ∃ b : L.Hom K, b.mapSections s = t ∧ b.mapSections u = v ∧ Dense {x | b.val x ≠ 0} := by
  obtain ⟨b, hb⟩ := dividesSection_of_reduced_quotient hs ht hr he
  have hd := (dense_nonzero_factors hb ht).2
  refine ⟨b, hb, ?_, hd⟩
  apply injective_quotientLinear t ht
  change meromorphicQuotient (b.mapSections u) t ht = meromorphicQuotient v t ht
  refine Eq.trans ?_ he
  subst t
  exact meromorphicQuotient_mapSections u b hs ht

end ComplexGeometry.LineCocycle
