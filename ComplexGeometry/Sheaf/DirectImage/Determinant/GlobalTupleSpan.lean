module

import ComplexGeometry.Sheaf.Module.Coordinates.TupleCoordinates
public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
import Mathlib.Geometry.Manifold.Complex

/-!
# A global frame spans all classes on a compact connected base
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
  [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X]
  {I : Type} [Fintype I] {v : I → moduleCohomology N 0}

set_option backward.isDefEq.respectTransparency false in
theorem IsFreeTuple.exists_linearCombination
    (h : IsFreeTuple (fun i ↦ moduleCohomologyZero N (v i)))
    (t : moduleCohomology N 0) :
    ∃ c : I → ℂ, (∑ i, c i • v i) = t := by
  classical
  let q (i : I) := h.coeff (le_refl ⊤) (moduleCohomologyZero N t) i
  let j : X → (⊤ : Opens X) := fun x ↦ ⟨x, trivial⟩
  have hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j := by
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    exact contMDiff_id
  choose c hc using fun i : I ↦
    ((q i).contMDiff.comp hj).mdifferentiable (by simp) |>.exists_eq_const_of_compactSpace
  have hq (i : I) : q i = (⟨fun _ ↦ c i, contMDiff_const⟩ : HolomorphicFunction E (⊤ : Opens X)) := by
    ext x
    exact congrFun (hc i) x.val
  refine ⟨c, (moduleCohomologyZero N).injective ?_⟩
  calc
    _ = ∑ i, (scalarEnd N (c i)).val.app (op ⊤) (moduleCohomologyZero N (v i)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ moduleCohomologyZero_smul N (c i) (v i))
    _ = _ := by
      have hh := h.sum_coeff (le_refl ⊤) (moduleCohomologyZero N t)
      change (∑ i, q i • HolomorphicModule.restrict N le_rfl (moduleCohomologyZero N (v i))) = _ at hh
      simp only [restrict_self] at hh
      change (∑ i, (show onOpen N ⊤ from (scalarEnd N (c i)).val.app (op ⊤) (moduleCohomologyZero N (v i)))) =
        (show onOpen N ⊤ from moduleCohomologyZero N t)
      rw [← hh]
      apply Finset.sum_congr rfl
      intro i _
      rw [scalarEnd_app]
      rw [hq]

end HolomorphicModule

end ComplexGeometry
