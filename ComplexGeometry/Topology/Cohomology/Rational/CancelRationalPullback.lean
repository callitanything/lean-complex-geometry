module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback

/-!
# Cancelling a rational cohomology isomorphism on the source
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem bijective_rationalPullback_of_comp {Z : Type} [TopologicalSpace Z] (n : ℕ)
    (i : C(X, Y)) (f : C(Y, Z))
    (hi : Bijective (RationalCohomology.pullback i n))
    (h : Bijective (RationalCohomology.pullback (f.comp i) n)) :
    Bijective (RationalCohomology.pullback f n) := by
  have hc : RationalCohomology.pullback (f.comp i) n =
      (RationalCohomology.pullback i n).comp (RationalCohomology.pullback f n) :=
    (RationalCohomology.pullback_comp i f n).symm
  constructor
  · intro a b hab
    apply h.1
    rw [hc]
    exact congrArg (RationalCohomology.pullback i n) hab
  · intro y
    obtain ⟨x, hx⟩ := h.2 (RationalCohomology.pullback i n y)
    refine ⟨x, hi.1 ?_⟩
    rw [hc] at hx
    exact hx

end ComplexGeometry
