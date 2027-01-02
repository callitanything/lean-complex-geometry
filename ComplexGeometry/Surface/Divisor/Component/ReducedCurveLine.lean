module

import ComplexGeometry.Divisor.Reduced.ReducedUnion
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Euler.EulerOperations
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction

/-!
# Divisor line and numerical invariants of a reduced curve
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] {f g : X → ℂ}
variable {T : Set X} {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections} {t : K.sections}


namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E S)

/-- The line of the reduced divisor with the given support. -/
@[expose] def reducedLine : LineCocycle E X X := h.exists_reduced_section.choose

@[expose] def reducedSection : h.reducedLine.sections := h.exists_reduced_section.choose_spec.choose

theorem isReduced_reducedSection : h.reducedLine.IsReducedSection h.reducedSection S :=
  h.exists_reduced_section.choose_spec.choose_spec

/-- The arithmetic genus of the reduced divisor with this support. A section with
the same support and nonreduced multiplicities can have a different arithmetic genus. -/
@[expose] def arithmeticGenus : ℤ := LineCocycle.arithmeticGenus h.reducedSection

variable [CompactSpace X] [T2Space X] (d : finrank ℂ E = 2)

@[expose] def intersectionNumber (k : IsAnalyticHypersurface E T) : ℤ :=
  h.reducedLine.intersectionNumber d k.reducedLine

include d in
theorem arithmeticGenus_eq (hs : L.IsReducedSection s S) :
    h.arithmeticGenus = LineCocycle.arithmeticGenus s := by
  obtain ⟨u,_⟩ := h.isReduced_reducedSection.exists_iso hs
  exact arithmeticGenus_eq_of_eulerClass_eq d h.isReduced_reducedSection.dense_nonzero
    hs.dense_nonzero u.eulerClass_eq

variable (k : IsAnalyticHypersurface E T)

theorem intersectionNumber_eq (hs : L.IsReducedSection s S) (ht : K.IsReducedSection t T) :
    h.intersectionNumber d k = L.intersectionNumber d K := by
  obtain ⟨u,_⟩ := h.isReduced_reducedSection.exists_iso hs
  obtain ⟨v,_⟩ := k.isReduced_reducedSection.exists_iso ht
  unfold intersectionNumber
  rw [u.intersectionNumber_left d,v.intersectionNumber_right d]

theorem intersectionNumber_comm : h.intersectionNumber d k = k.intersectionNumber d h :=
  LineCocycle.intersectionNumber_comm d _ _

omit [CompactSpace X] [T2Space X] in
theorem commonZeros_reducedSection :
    commonZeros h.reducedSection k.reducedSection = S ∩ T := by
  ext y
  exact and_congr (h.isReduced_reducedSection.eq_zero_iff y) (k.isReduced_reducedSection.eq_zero_iff y)

theorem ncard_inter_le_intersectionNumber (hf : (S ∩ T).Finite) :
    ((S ∩ T).ncard : ℤ) ≤ h.intersectionNumber d k := by
  rw [← h.commonZeros_reducedSection k] at hf ⊢
  exact ncard_commonZeros_le_intersectionNumber d h.isReduced_reducedSection.dense_nonzero hf

theorem intersectionNumber_nonneg (hf : (S ∩ T).Finite) : 0 ≤ h.intersectionNumber d k :=
  (Int.natCast_nonneg _).trans (h.ncard_inter_le_intersectionNumber d k hf)

theorem intersectionNumber_pos_iff (hf : (S ∩ T).Finite) :
    0 < h.intersectionNumber d k ↔ (S ∩ T).Nonempty := by
  rw [← h.commonZeros_reducedSection k] at hf ⊢
  exact LineCocycle.intersectionNumber_pos_iff d h.isReduced_reducedSection.dense_nonzero hf

end IsAnalyticHypersurface

end ComplexGeometry
