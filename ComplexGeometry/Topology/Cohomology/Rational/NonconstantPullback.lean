module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
public import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomologyRank

/-!
# Detecting nonconstant maps by rational cohomology in degree one
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem exists_ne_of_injective_rationalPullback [Nonempty X] (f : C(X, Y))
    (hy : 0 < Module.finrank ℚ (RationalCohomology Y 1))
    (hf : Injective (RationalCohomology.pullback f 1)) :
    ∃ x y : X, f x ≠ f y := by
  by_contra hn
  push Not at hn
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let u : C(X, PUnit) := ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  let v : C(PUnit, Y) := ⟨fun _ ↦ f x₀, continuous_const⟩
  have he : v.comp u = f := by
    ext x
    exact (hn x x₀).symm
  have hb : bettiNumber PUnit 1 = 0 := firstBettiNumber_eq_zero_of_simplyConnected PUnit
  have hr : Module.rank ℚ (RationalCohomology PUnit 1) = 0 := by
    rw [bettiNumber_eq_rank_rationalCohomology, Cardinal.toENat_eq_zero] at hb
    exact hb
  let : Subsingleton (RationalCohomology PUnit 1) := (rank_zero_iff (R := ℚ)).mp hr
  have hh : ∀ a b : RationalCohomology Y 1, RationalCohomology.pullback f 1 a =
      RationalCohomology.pullback f 1 b := by
    intro a b
    rw [← he, ← RationalCohomology.pullback_comp]
    exact congrArg (RationalCohomology.pullback u 1) (Subsingleton.elim _ _)
  let : Subsingleton (RationalCohomology Y 1) := ⟨fun a b ↦ hf (hh a b)⟩
  have hz : Module.finrank ℚ (RationalCohomology Y 1) = 0 := Module.finrank_zero_of_subsingleton
  omega

end ComplexGeometry
