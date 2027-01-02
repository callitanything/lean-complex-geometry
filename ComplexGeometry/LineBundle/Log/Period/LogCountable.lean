module

import ComplexGeometry.LineBundle.Log.LogHomClass
import ComplexGeometry.LineBundle.Log.Period.TrivialLogRange
import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomologyRank
public import ComplexGeometry.LineBundle.Picard.Basic
public import Mathlib.LinearAlgebra.Countable
public import ComplexGeometry.LineBundle.Log.LogClass
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic

/-!
# Counting additive classes over a given Picard class
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle.LogAtlas

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (u : L.LogAtlas) (v : K.LogAtlas)
  [T2Space M] [ParacompactSpace M]

theorem sub_mem_range_of_picardClass_eq (h : L.picardClass = K.picardClass) :
    v.holomorphicClass - u.holomorphicClass ∈ LinearMap.range (rationalToHolomorphic E M 1) := by
  rw [← u.holomorphicClass_hom v]
  apply (u.hom v).holomorphicClass_mem_range_of_isTrivial
  exact (isTrivial_homLine_iff).mpr ((picardClass_eq_iff L K).mp h)

theorem countable_holomorphicClasses_of_picardClass_eq
    (hb : firstBettiNumber M ≠ ⊤) (a : PicardGroup E M) :
    {x : holomorphicCohomology E M 1 |
      ∃ (I : Type) (A : LineCocycle E M I) (w : A.LogAtlas),
        A.picardClass = a ∧ w.holomorphicClass = x}.Countable := by
  classical
  let T : Set (holomorphicCohomology E M 1) :=
    {x | ∃ (I : Type) (A : LineCocycle E M I) (w : A.LogAtlas),
      A.picardClass = a ∧ w.holomorphicClass = x}
  by_cases ht : T.Nonempty
  · obtain ⟨x₀, I₀, A₀, w₀, h₀, hx₀⟩ := ht
    let : FiniteDimensional ℚ (RationalCohomology M 1) :=
      (finiteDimensional_rationalCohomology_iff M 1).mpr hb
    let : Countable (RationalCohomology M 1) := Countable.of_moduleFinite (R := ℚ)
    apply (Set.countable_range (fun r : RationalCohomology M 1 ↦
      w₀.holomorphicClass + rationalToHolomorphic E M 1 r)).mono
    intro x hx
    obtain ⟨I, A, w, hA, hw⟩ := hx
    have hr := w₀.sub_mem_range_of_picardClass_eq w (h₀.trans hA.symm)
    obtain ⟨r, hr⟩ := hr
    refine ⟨r, ?_⟩
    change w₀.holomorphicClass + rationalToHolomorphic E M 1 r = x
    rw [hr, hw]
    abel
  · have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp ht
    change T.Countable
    rw [he]
    exact Set.countable_empty

end LineCocycle.LogAtlas

end ComplexGeometry
