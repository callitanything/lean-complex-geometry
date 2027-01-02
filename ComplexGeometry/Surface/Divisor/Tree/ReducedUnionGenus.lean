module

public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Divisor.Reduced.ReducedUnion
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
import ComplexGeometry.Surface.Normalization.Euler

/-!
# Numerical additivity for unions of reduced curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] {f g : X → ℂ}
variable {T : Set X} {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections} {t : K.sections}
variable [CompactSpace X] [T2Space X] (d : finrank ℂ E = 2)
namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E S) (k : IsAnalyticHypersurface E T)

omit [CompactSpace X] [T2Space X] in
theorem empty (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] : IsAnalyticHypersurface E (∅ : Set X) := by
  intro y
  exact ⟨fun _ ↦ 1,contMDiffAt_const,
    (Eventually.of_forall fun _ ↦ one_ne_zero).frequently,
    Eventually.of_forall fun _ ↦ by simp⟩

omit [CompactSpace X] in
include d h k in
theorem union_of_finite (hf : (S ∩ T).Finite) : IsAnalyticHypersurface E (S ∪ T) :=
  (h.isReduced_reducedSection.tensor_of_finite d.ge k.isReduced_reducedSection hf).isAnalyticHypersurface

include d h k in
theorem arithmeticGenus_union (hu : IsAnalyticHypersurface E (S ∪ T)) (hf : (S ∩ T).Finite) :
    hu.arithmeticGenus = h.arithmeticGenus + k.arithmeticGenus + h.intersectionNumber d k - 1 :=
  (hu.arithmeticGenus_eq d (h.isReduced_reducedSection.tensor_of_finite d.ge
    k.isReduced_reducedSection hf)).trans (LineCocycle.arithmeticGenus_add d
      h.isReduced_reducedSection.dense_nonzero k.isReduced_reducedSection.dense_nonzero)

variable {Z : Set X} (u : IsAnalyticHypersurface E Z)

theorem intersectionNumber_union (hu : IsAnalyticHypersurface E (S ∪ T)) (hf : (S ∩ T).Finite) :
    hu.intersectionNumber d u = h.intersectionNumber d u + k.intersectionNumber d u :=
  (hu.intersectionNumber_eq d u (h.isReduced_reducedSection.tensor_of_finite d.ge
    k.isReduced_reducedSection hf) u.isReduced_reducedSection).trans
      (intersectionNumber_tensor_left d _ _ _)

omit [CompactSpace X] [T2Space X] in
theorem arithmeticGenus_congr (e : S = T) :
    h.arithmeticGenus = k.arithmeticGenus := by subst T; rfl

theorem intersectionNumber_congr_left (e : S = T) :
    h.intersectionNumber d u = k.intersectionNumber d u := by subst T; rfl

theorem intersectionNumber_empty :
    (empty E X).intersectionNumber d h = 0 := by
  have he := (empty E X).commonZeros_reducedSection h
  rw [empty_inter] at he
  exact (LineCocycle.intersectionNumber_eq_zero_iff d
    (empty E X).isReduced_reducedSection.dense_nonzero (he.symm ▸ finite_empty)).mpr he

include d in
theorem arithmeticGenus_empty : (empty E X).arithmeticGenus = 1 := by
  have he := (empty E X).arithmeticGenus_union d (empty E X)
    (by simp only [empty_union]; exact empty E X) (by simp)
  rw [intersectionNumber_empty] at he
  rw [arithmeticGenus_congr _ (empty E X) (empty_union _)] at he
  omega

end IsAnalyticHypersurface

end ComplexGeometry
