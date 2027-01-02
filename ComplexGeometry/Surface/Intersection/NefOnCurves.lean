module

import ComplexGeometry.Surface.Fibration.Divisor.RelativeCanonicalDegree
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Divisor.Reduced.ReducedDivision

/-!
# Numerical nonnegativity tested on irreducible curves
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

/-- Test nonnegativity on reduced irreducible compact curves. On a general
compact complex surface no equivalence with analytic nefness is asserted. -/
def IsNefOnCurves (d : finrank ℂ E = 2) (L : LineCocycle E M ι) : Prop :=
  ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S), IsIrreducibleAnalyticSubset E S →
    0 ≤ L.intersectionNumber d C.reducedLine

theorem IsNefOnCurves.intersection_nonneg (h : L.IsNefOnCurves d)
    (ht : Dense {x | t.val x ≠ 0}) : 0 ≤ L.intersectionNumber d K := by
  let D := IsCompactDivisor.of_dense ht
  let := D.finite.fintype
  rw [← D.degree_eq_intersectionNumber, D.degree_eq_sum_component]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (Int.natCast_nonneg _) ?_
  rw [IsCompactDivisor.degree_eq_intersectionNumber]
  exact h (D.component i) i.property.1.1

/-- Curve tests are equivalent to testing every effective divisor,
including those with multiplicities. It suffices to use point-indexed lines. -/
theorem isNefOnCurves_iff (d : finrank ℂ E = 2) (L : LineCocycle E M ι) :
    L.IsNefOnCurves d ↔ ∀ (A : LineCocycle E M M) (v : A.sections),
      Dense {x | v.val x ≠ 0} → 0 ≤ L.intersectionNumber d A :=
  ⟨fun h _ _ hv ↦ h.intersection_nonneg hv,
    fun h _ C _ ↦ h C.reducedLine C.reducedSection C.isReduced_reducedSection.dense_nonzero⟩

theorem IsNefOnCurves.tensor (h : L.IsNefOnCurves d) (g : K.IsNefOnCurves d) :
    (L.tensor K).IsNefOnCurves d := by
  intro S C hc
  rw [intersectionNumber_tensor_left]
  exact add_nonneg (h C hc) (g C hc)

theorem IsNefOnCurves.power (h : L.IsNefOnCurves d) (m : ℕ) :
    (L.power m).IsNefOnCurves d := by
  intro S C hc
  rw [intersectionNumber_power_left]
  exact mul_nonneg (by positivity) (h C hc)

theorem IsNefOnCurves.of_power {m : ℤ} (h : (L.power m).IsNefOnCurves d) (hm : 0 < m) :
    L.IsNefOnCurves d := by
  intro S C hc
  have hi := h C hc
  rw [intersectionNumber_power_left] at hi
  exact nonneg_of_mul_nonneg_right hi hm

theorem IsNefOnCurves.of_iso (h : K.IsNefOnCurves d) (e : L.Iso K) :
    L.IsNefOnCurves d := by
  intro S C hc
  rw [e.intersectionNumber_left]
  exact h C hc

end ComplexGeometry.LineCocycle
