module

import ComplexGeometry.Topology.Betti.FirstBettiZero
import ComplexGeometry.LineBundle.Exponential.Kernel
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Injectivity of the exponential for vanishing first Betti number
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open ANNS.AlgebraicTopology
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PicardGroup

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [ParacompactSpace X]

theorem injective_exponentialClass_of_firstBetti_zero (hb : bettiNumber X 1 = 0) :
    Injective (exponentialClass (E := E) (M := X)) := by
  intro x y hxy
  have hz : exponentialClass (x - y) = 1 := by
    rw [exponentialClass_sub, hxy]
    simp
  obtain ⟨z, hz⟩ := (exponentialClass_eq_one_iff (x - y)).mp hz
  let : Subsingleton (SingularCohomology X ℤ 1) :=
    subsingleton_singular_integer_one_of_firstBetti_zero X (locallyContractible_of_real_model E X) hb
  apply sub_eq_zero.mp
  rw [← hz, Subsingleton.elim z 0, map_zero]

end PicardGroup

end ComplexGeometry
