module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback

/-!
# Injectivity of pullback from surjectivity on rational homology
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

theorem RationalCohomology.injective_pullback_of_surjective_map
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {n : ℕ} (hs : Surjective (RationalHomology.map f n)) :
    Injective (RationalCohomology.pullback f n) := by
  intro α β h
  apply (RationalCohomology.periods Y n).injective
  ext z
  obtain ⟨w, rfl⟩ := hs z
  have hp := congrArg (fun q ↦ RationalCohomology.periods X n q w) h
  simpa only [RationalCohomology.periods_pullback, LinearMap.comp_apply] using hp

end ComplexGeometry
