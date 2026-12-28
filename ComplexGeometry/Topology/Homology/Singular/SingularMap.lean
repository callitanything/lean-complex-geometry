module

public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology

/-!
# Functoriality of the edge presentation of singular homology
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Function Simplicial unitInterval

namespace ComplexGeometry

universe u

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace FirstHomology

/-- Map of integral homology groups induced by a continuous map. -/
def map (f : C(X, Y)) : FirstHomology X →+ FirstHomology Y :=
  (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj Singular.integerCoefficients.{u}).map
    (TopCat.ofHom f)).hom.toAddMonoidHom

@[simp] theorem map_id (x : FirstHomology X) : map (ContinuousMap.id X) x = x :=
  ConcreteCategory.congr_hom
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj Singular.integerCoefficients.{u}).map_id
      (TopCat.of X)) x

theorem map_comp (f : C(X, Y)) (g : C(Y, Z)) (x : FirstHomology X) :
    map (g.comp f) x = map g (map f x) :=
  ConcreteCategory.congr_hom
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj Singular.integerCoefficients.{u}).map_comp
      (TopCat.ofHom f) (TopCat.ofHom g)) x

/-- The isomorphism on homology induced by a homeomorphism. -/
def homeomorphEquiv (e : X ≃ₜ Y) : FirstHomology X ≃+ FirstHomology Y :=
  (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj Singular.integerCoefficients.{u}).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e)).toLinearEquiv.toAddEquiv

end FirstHomology

namespace Singular

variable (f : C(X, Y))

def mapEdges : EdgeQuotient X →+ EdgeQuotient Y :=
  liftEdge (fun u ↦ edge (f.comp u)) (fun s ↦ edge_face (f.comp s))

@[simp] theorem mapEdges_edge (u : C(I, X)) : mapEdges f (edge u) = edge (f.comp u) := by
  exact liftEdge_edge (fun v ↦ edge (f.comp v)) (fun s ↦ edge_face (f.comp s)) u

abbrev chainMap : chains X ⟶ chains Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) integerCoefficients.{u}

theorem project_chainMap (a : (chains X).X 1) :
    project Y (((chainMap f).f 1) a) = mapEdges f (project X a) := by
  have h : (project Y).comp ((chainMap f).f 1).hom.toAddMonoidHom =
      (mapEdges f).comp (project X) := by
    apply chain_hom_ext
    intro s
    let F := TopCat.toSSet.map (TopCat.ofHom f)
    have ht : ((chainMap f).f 1) (simplexGenerator.{u, 0} (singularSet X) s) =
        simplexGenerator.{u, 0} (singularSet Y) (F.app (Opposite.op ⦋1⦌) s) :=
      ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f (singularSet X) (singularSet Y) F
        integerCoefficients.{u} s) (ULift.up 1)
    change project Y (((chainMap f).f 1) _) = mapEdges f (project X _)
    rw [ht, project_generator, project_generator, mapEdges_edge]
    rfl
  exact DFunLike.congr_fun h a

theorem firstHomologyEquivCycles_map (a : FirstHomology X) :
    (firstHomologyEquivCycles Y (FirstHomology.map f a)).val =
      mapEdges f (firstHomologyEquivCycles X a).val := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective ((chains X).homologyπ 1)).mp inferInstance a
  have hn : FirstHomology.map f (((chains X).homologyπ 1) z) =
      ((chains Y).homologyπ 1) (HomologicalComplex.cyclesMap (chainMap f) 1 z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (chainMap f) 1) z
  have hi : ((chains Y).iCycles 1) (HomologicalComplex.cyclesMap (chainMap f) 1 z) =
      ((chainMap f).f 1) (((chains X).iCycles 1) z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (chainMap f) 1) z
  rw [hn, firstHomologyEquivCycles_homologyπ, firstHomologyEquivCycles_homologyπ, hi,
    project_chainMap]

end Singular

end ComplexGeometry
