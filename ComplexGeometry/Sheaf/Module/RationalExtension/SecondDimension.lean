module

import ComplexGeometry.Sheaf.Cohomology.Connecting.SurjectiveQuotient
import ComplexGeometry.Sheaf.Module.RationalExtension.Exact
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Sheaf.Module.RationalExtension.Arrows

/-!
# The second cohomology dimension of a triangular extension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

open CategoryTheory Module

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

/-- The connecting map in degree one vanishes by the lifting property.
The connecting map in degree two vanishes when its target vanishes. -/
theorem finrank_two [FiniteDimensional ℂ (holomorphicCohomology E X 2)]
    (hs : Surjective (moduleCohomologyMap 1 (T.projection E)))
    (hz : Subsingleton (holomorphicCohomology E X 3)) :
    finrank ℂ (moduleCohomology (T.moduleSheaf E) 2) =
      2 * finrank ℂ (holomorphicCohomology E X 2) := by
  have h := T.shortExact E
  let : FiniteDimensional ℂ (moduleCohomology (T.shortComplex E).X₁ 2) :=
    inferInstanceAs (FiniteDimensional ℂ (holomorphicCohomology E X 2))
  let : FiniteDimensional ℂ (moduleCohomology (T.shortComplex E).X₃ 2) :=
    inferInstanceAs (FiniteDimensional ℂ (holomorphicCohomology E X 2))
  rw [two_mul]
  exact finrank_moduleCohomology_succ_of_surjective h 1 hs
    (surjective_moduleCohomologyMap_of_subsingleton h 2 hz)

end ComplexGeometry.RationalExtension
