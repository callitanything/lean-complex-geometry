module

import ComplexGeometry.Surface.Intersection.Adjoint.Component
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Divisor.Residual.CancelSectionGerm
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Removing the components of strictly negative degree
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

universe u

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type u} {μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}

/-- Strip off components of negative degree. If each removed component
annihilates the orthogonal lines, every pairing with them is preserved. -/
theorem exists_orthogonal_residual (h : (H.power (-1)).IsNefOnCurves d)
    (hc : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → H.intersectionNumber d C.reducedLine < 0 →
      ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
        C.reducedLine.intersectionNumber d B = 0)
    {s : L.sections} (hs : s ≠ 0) :
    ∃ (R : LineCocycle E M M) (r : R.sections), r ≠ 0 ∧
      H.intersectionNumber d R = 0 ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
        R.intersectionNumber d B = L.intersectionNumber d B := by
  generalize hn : (-(H.intersectionNumber d L)).toNat = n
  induction n using Nat.strong_induction_on generalizing ι L with
  | ind n ih =>
    have hd := L.dense_nonzero hs
    have hj := h.intersection_nonneg hd
    rw [intersectionNumber_power_left,neg_one_mul] at hj
    rcases (neg_nonneg.mp hj).lt_or_eq with hl | hz
    · let D := IsCompactDivisor.of_dense hd
      obtain ⟨i,hi⟩ := D.exists_component_of_negative hl
      have hr := (D.component i).isReduced_reducedSection
      obtain ⟨f,hf⟩ := (hr.dividesSection_iff (t := s)).mpr
        fun _ hx ↦ IsCompactDivisor.component_zero i hx
      have hne : f ≠ 0 := by
        obtain ⟨x,hx⟩ := (dense_nonzero_factors hf hd).2.nonempty
        intro hz
        exact hx (by rw [hz]; rfl)
      let A := (D.component i).reducedLine
      have ht : (-(H.intersectionNumber d (A.homLine L))).toNat < n := by
        rw [intersectionNumber_homLine_right]
        change H.intersectionNumber d A < 0 at hi
        omega
      obtain ⟨R,r,hr,ho,he⟩ := ih _ ht hne rfl
      refine ⟨R,r,hr,ho,fun B hb ↦ ?_⟩
      rw [he B hb, intersectionNumber_homLine_left, hc (D.component i) i.property.1.1 hi B hb,
        sub_zero]
    exact ⟨L.centered,L.centeredIso.symm.sectionsEquiv s,
      (map_ne_zero_iff _ L.centeredIso.symm.sectionsEquiv.injective).mpr hs,
      (L.centeredIso.intersectionNumber_right d H).trans hz,
      fun B _ ↦ L.centeredIso.intersectionNumber_left d B⟩

end ComplexGeometry.LineCocycle
