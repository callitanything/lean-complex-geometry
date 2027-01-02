module

import ComplexGeometry.Topology.Homology.Singular.PathChains
import ComplexGeometry.Topology.Homology.MayerVietoris.MayerVietorisSplit
public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

/-!
# The connecting class of a loop in two arcs

The class of the loop going from x to y through U and returning
through V goes to [y] - [x] in H₀(U ∩ V).
-/

public section

open CategoryTheory AlgebraicTopology HomologicalComplex TauCeti Set

universe u

namespace ComplexGeometry.Singular

variable {X : Type u} [TopologicalSpace X] {U V : Set X}

private theorem boundary_subtypePath {x y : U} (p : Path x y) :
    (chains X).d 1 0 ((chainMap (ContinuousMap.subtypeVal U)).f 1 (pathGenerator p)) =
      pointGenerator y.val - pointGenerator x.val := by
  rw [HomologicalComplex.Hom.comm_apply, pathGenerator_boundary, map_sub,
    chainMap_pointGenerator, chainMap_pointGenerator]
  rfl

theorem mayerVietorisδ_hurewicz_trans
    (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = univ)
    {x y : X} (hx : x ∈ U ∩ V) (hy : y ∈ U ∩ V)
    (p : Path x y) (q : Path y x) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ V) :
    TopCat.mayerVietorisδ (X := TopCat.of X) integerCoefficients.{u} hU hV h 1 0 rfl
      (hurewicz x (.of (.mk (p.trans q)))).toAdd =
      singularHomology₀Section integerCoefficients.{u} (X := TopCat.of ↥(U ∩ V))
          ⟨y, hy⟩ (ULift.up 1) -
        singularHomology₀Section integerCoefficients.{u} (X := TopCat.of ↥(U ∩ V))
          ⟨x, hx⟩ (ULift.up 1) := by
  let a : Path (⟨x,hx.1⟩ : U) ⟨y,hy.1⟩ :=
    ⟨⟨fun t ↦ ⟨p t,hp t⟩,p.continuous.subtype_mk _⟩,Subtype.ext p.source,Subtype.ext p.target⟩
  let b : Path (⟨y,hy.2⟩ : V) ⟨x,hx.2⟩ :=
    ⟨⟨fun t ↦ ⟨q t,hq t⟩,q.continuous.subtype_mk _⟩,Subtype.ext q.source,Subtype.ext q.target⟩
  let t := (chainMap (ContinuousMap.subtypeVal U)).f 1 (pathGenerator a) +
    (chainMap (ContinuousMap.subtypeVal V)).f 1 (pathGenerator b)
  have ht : (chains X).d 1 0 t = 0 := by
    simp only [t, map_add, boundary_subtypePath, sub_add_sub_cancel, sub_self]
  let z := (chains X).moduleCatCyclesMk t 0 (by simp) ht
  have hz : (chains X).iCycles 1 z = t := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  have hclass : (hurewicz x (.of (.mk (p.trans q)))).toAdd = (chains X).homologyπ 1 z := by
    apply (firstHomologyEquivCycles X).injective
    apply Subtype.ext
    rw [hurewicz_edge, firstHomologyEquivCycles_homologyπ, hz]
    change edge (p.trans q).toContinuousMap = _
    rw [edge_trans]
    unfold t
    rw [map_add, project_chainMap, project_chainMap, project_pathGenerator,
      project_pathGenerator, mapEdges_edge, mapEdges_edge]
    rfl
  rw [hclass, ← homologyπ_pointCycle, ← homologyπ_pointCycle]
  refine Eq.trans ?_ (map_sub ((chains ↥(U ∩ V)).homologyπ 0).hom
    (pointCycle (⟨y,hy⟩ : ↥(U ∩ V))) (pointCycle (⟨x,hx⟩ : ↥(U ∩ V))))
  refine mayerVietorisδ_split hU hV h 0 z (pathGenerator a) (pathGenerator b) _ hz.symm ?_ ?_
  · rw [map_sub, iCycles_pointCycle, iCycles_pointCycle, map_sub, chainMap_pointGenerator,
      chainMap_pointGenerator, pathGenerator_boundary]
    rfl
  · rw [map_sub, iCycles_pointCycle, iCycles_pointCycle, map_sub, chainMap_pointGenerator,
      chainMap_pointGenerator, pathGenerator_boundary, neg_sub]
    rfl

end ComplexGeometry.Singular
