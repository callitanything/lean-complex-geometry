module

import ComplexGeometry.Surface.Normalization.JetLift
import ComplexGeometry.Divisor.Component.NegativeRestriction
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import ComplexGeometry.Divisor.Residual.DivisorFactorSequence
import ComplexGeometry.Sheaf.Coherent.CompactCohomologyBounds
import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
import ComplexGeometry.Surface.Divisor.Cohomology.CompactComponentInduction

/-!
# High multidegree vanishing for compact divisors with arbitrary multiplicities
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u v

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] {ι : Type u} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2)

namespace LineCocycle.IsCompactDivisor

include D d in
/-- A single multidegree threshold works for all ambient lines, even on a
noncompact surface. The line is tested on each reduced normalized component. -/
theorem exists_bound_cohomology_one :
    ∃ n : ℤ, ∀ {κ : Type v} (K : LineCocycle E X κ),
      (∀ j, n < K.degreeOnCurve (D.normalization j d).holomorphic) →
      Subsingleton (moduleCohomology (divisorModule s K) 1) := by
  refine D.induction (fun _ t ↦ ∃ n : ℤ, ∀ {κ : Type v} (K : LineCocycle E X κ),
    (∀ j, n < K.degreeOnCurve (D.normalization j d).holomorphic) →
    Subsingleton (moduleCohomology (divisorModule t K) 1)) ?_ ?_
  · intro μ J t h
    refine ⟨0,fun K _ ↦ ?_⟩
    exact (cohomology_of_finite_stalk_support (A := divisorModule t K)
      Set.finite_empty (fun x _ ↦ (isDivisorLine_divisorModule K t).subsingleton (h x))
      (fun _ hx ↦ (notMem_empty _ hx).elim) 1).2 le_rfl
  · intro μ J t j g ht _ he ih
    obtain ⟨n,hn⟩ := ih
    let R := (D.component j).reducedLine.homLine J
    let C := D.normalization j d
    let H := C.isNormalization.branchJetDivisor d (D.component j)
    let m := 2 * (curveGenus C.Source : ℤ) - 2 + CurveDivisor.degree H
    refine ⟨max n (m + R.degreeOnCurve C.holomorphic),?_⟩
    intro κ K hk
    have hz := hn K (fun c ↦ lt_of_le_of_lt (le_max_left _ _) (hk c))
    have hd : m < (R.homLine K).degreeOnCurve C.holomorphic := by
      rw [degreeOnCurve_homLine]
      exact lt_sub_iff_add_lt.mpr (lt_of_le_of_lt (le_max_right _ _) (hk j))
    have hv := C.isNormalization.subsingleton_cohomology_one_of_degree d
      (R.homLine K) (D.component j).isReduced_reducedSection hd
    have hx := moduleCohomologyMap_exact (shortExact_divisorFactorSequence K he ht) 1
    have hzero (w : moduleCohomology (divisorModule t K) 1) : w = 0 := by
      obtain ⟨v,hv'⟩ := (hx w).mp (hz.elim _ _)
      erw [← hv',hv.elim v 0,map_zero]
      rfl
    exact ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩

end LineCocycle.IsCompactDivisor

end ComplexGeometry
