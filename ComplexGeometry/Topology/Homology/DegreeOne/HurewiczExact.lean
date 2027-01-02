module

import ComplexGeometry.Topology.FiberBundle.Exact.VerticalLoop
public import Mathlib.Algebra.Exact.Basic
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Right exactness of first homology from a sequence of fundamental groups
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {F X B : Type} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace B]
  [PathConnectedSpace F] [PathConnectedSpace X] [PathConnectedSpace B]
  {i : C(F, X)} {p : C(X, B)} {y : F} {x : X} {b : B}

theorem exact_firstHomology_of_exact_fundamentalGroup
    (hi : i y = x) (hp : p x = b)
    (he : ∀ g, FundamentalGroup.mapOfEq p hp g = 1 ↔
      ∃ k, FundamentalGroup.mapOfEq i hi k = g)
    (hs : Surjective (FundamentalGroup.mapOfEq p hp)) :
    Exact (FirstHomology.map i) (FirstHomology.map p) := by
  intro z
  constructor
  · intro hz
    obtain ⟨g, hg, hpg⟩ := exists_vertical_loop_of_map_eq_zero hp hs hz
    obtain ⟨k, hk⟩ := (he g).mp hpg
    refine ⟨(hurewicz y k).toAdd, ?_⟩
    rw [hurewicz_mapOfEq y i hi k, hk]
    exact hg
  · rintro ⟨u, rfl⟩
    obtain ⟨k, hk⟩ := (isAbelianization_hurewicz y).surjective (Multiplicative.ofAdd u)
    have hk' : (hurewicz y k).toAdd = u := congrArg Multiplicative.toAdd hk
    rw [← hk', hurewicz_mapOfEq y i hi k, hurewicz_mapOfEq x p hp]
    rw [(he _).mpr ⟨k, rfl⟩, map_one]
    rfl

end ComplexGeometry
