module

public import TauCeti.AlgebraicTopology.Singular.Reduced
public import ComplexGeometry.Topology.Homology.Singular.SingularMap

/-!
# Point and path generators with lifted integral coefficients

Relate the singular generators used in the edge presentation of H₁
to the zeroth homology section and to concrete chain boundaries.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex TauCeti
open scoped Simplicial unitInterval

universe u

namespace ComplexGeometry.Singular

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The singular zero-simplex at a point, with coefficient one. -/
def pointGenerator (x : X) : (chains X).X 0 :=
  simplexGenerator.{u,0} _ ((vertexEquiv X).symm x)

/-- The zero-cycle represented by a point. -/
def pointCycle (x : X) : (chains X).cycles 0 :=
  (chains X).cycles₀Iso.inv (pointGenerator x)

theorem iCycles_pointCycle (x : X) :
    (chains X).iCycles 0 (pointCycle x) = pointGenerator x := by
  rw [pointCycle, ← ConcreteCategory.comp_apply]
  simp

theorem homologyπ_pointCycle (x : X) :
    (chains X).homologyπ 0 (pointCycle x) =
      singularHomology₀Section integerCoefficients.{u} (X := TopCat.of X) x (ULift.up 1) := by
  rw [singularHomology₀Section_def]
  exact ConcreteCategory.congr_hom (SSet.ιChainComplex_cycles₀Iso_inv_homologyπ
    integerCoefficients.{u} ((vertexEquiv X).symm x)) (ULift.up 1)

theorem chainMap_pointGenerator (f : C(X,Y)) (x : X) :
    (chainMap f).f 0 (pointGenerator x) = pointGenerator (f x) := by
  exact ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f (singularSet X) (singularSet Y)
    (TopCat.toSSet.map (TopCat.ofHom f)) integerCoefficients.{u} ((vertexEquiv X).symm x))
    (ULift.up 1)

variable {x y : X}

/-- The singular edge of a parametrized path. -/
def pathGenerator (p : Path x y) : (chains X).X 1 :=
  simplexGenerator.{u,0} _ ((edgeEquiv X).symm p.toContinuousMap)

theorem pathGenerator_boundary (p : Path x y) :
    (chains X).d 1 0 (pathGenerator p) = pointGenerator y - pointGenerator x := by
  apply (coordinates (vertexEquiv X)).injective
  rw [pathGenerator, simplexGenerator_one_boundary, Equiv.apply_symm_apply, map_sub]
  simp only [pointGenerator, coordinates_generator, Equiv.apply_symm_apply, Path.coe_toContinuousMap,
    Path.target, Path.source]

theorem project_pathGenerator (p : Path x y) :
    project X (pathGenerator p) = edge p.toContinuousMap := by
  rw [pathGenerator, project_generator, Equiv.apply_symm_apply]

end ComplexGeometry.Singular
