module

import ComplexGeometry.Sheaf.Module.Tuple.TupleClassValue
import ComplexGeometry.Sheaf.Module.Coordinates.TupleValueChange
public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple

/-!
# Linear independence over the constants of a global frame
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  [Nonempty X]
  {I : Type} [Fintype I] {v : I → moduleCohomology N 0}

theorem IsFreeTuple.linearIndependent_classes
    (h : IsFreeTuple (fun i ↦ moduleCohomologyZero N (v i))) :
    LinearIndependent ℂ v := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  apply LinearIndependent.of_comp (h.classValue x)
  have he : (h.classValue x ∘ v) = (fun i : I ↦ Pi.single i (1 : ℂ)) := by
    funext j i
    change h.value (moduleCohomologyZero N (v j)) x i = _
    rw [h.value_self (show x ∈ (⊤ : Opens X) from trivial)]
    simp [Pi.single_apply, eq_comm]
  rw [he]
  exact Pi.linearIndependent_single_one I ℂ

end HolomorphicModule

end ComplexGeometry
