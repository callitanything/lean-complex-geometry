module

public import ComplexGeometryHRR.TriangleClass
public import ComplexGeometry.Curve.Chern.PointChernEvaluation
public import ComplexGeometry.Topology.Winding.Period

@[expose] public section

open CategoryTheory AtiyahSinger ComplexGeometry ComplexGeometry.Singular
open ANNS.Integral.SimplicialCochains
open scoped Simplicial
namespace IndexInterop
noncomputable section

abbrev deletedPlane := ({0}ᶜ : Set LiftPlane)
def toComplex : C(deletedPlane, ℂ) := ⟨fun v ↦ v.val.down, by fun_prop⟩

theorem toComplex_ne (x : deletedPlane) : toComplex x ≠ 0 :=
  fun h ↦ x.property (ULift.ext h)

def boundaryTurn : (planePair.singularHomology integerCoefficients.{0} 2 : ModuleCat.{0} ℤ) →ₗ[ℤ] ℤ :=
  (Winding.periods toComplex toComplex_ne).comp
    (planePair.singularHomologyδ integerCoefficients.{0} 2 1 rfl).hom

theorem triangle_winding : boundaryTurn triangleClass = 1 := by
  let P := subsetPair deletedPlane
  let w := Winding.cochain (ULift.down : LiftPlane → ℂ)
  let a := Winding.cocycle toComplex toComplex_ne
  have ha : pullback ℤ P.hom 1 w = a.val := rfl
  have hz : pullback ℤ P.hom 2 (differential P.right ℤ 1 w) = 0 := by
    funext s
    apply Winding.closedOn ULift.down (D := deletedPlane) continuous_uliftDown.continuousOn
      (fun x h ↦ toComplex_ne ⟨x, h⟩) (P.hom.app _ s)
    intro t
    exact (s.down.hom t).property
  obtain ⟨v,hv,hc⟩ := lift_simplex deletedPlane complexOrientationTriangle
    ⟨complexOrientationRelativeChain, complexOrientationRelativeChain_mem_cycles⟩ rfl
  have h := boundary_on_simplex (P := P) w a ha hz complexOrientationTriangle v hv
  rw [hc] at h
  refine h.trans ?_
  rw [differential_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_smul, neg_one_smul, even_two, Even.neg_one_pow]
  change Winding.turn (triEdge 0) - Winding.turn (triEdge 1) + Winding.turn (triEdge 2) = 1
  rw [tri_turns.1, tri_turns.2.1, tri_turns.2.2]
  norm_num

end
end IndexInterop
