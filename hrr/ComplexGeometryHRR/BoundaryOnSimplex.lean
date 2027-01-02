module

public import ComplexGeometry.Topology.Winding.Period
public import ComplexGeometry.Topology.Cohomology.Evaluation.BoundaryEvaluation
public import ComplexGeometry.Topology.Cohomology.Evaluation.RelativeEvaluation

@[expose] public section

open CategoryTheory ANNS ANNS.AlgebraicTopology
open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open scoped Simplicial Classical
open ComplexGeometry.Singular
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

namespace IndexInterop
noncomputable section

theorem boundary_on_simplex {P : SSetPair.{0}} (w : Cochain P.right ℤ 1)
    (a : SC (G := ℤ) P.left 1) (ha : pullback ℤ P.hom 1 w = a.val)
    (hz : pullback ℤ P.hom 2 (differential P.right ℤ 1 w) = 0)
    (s : P.right _⦋2⦌) (v : (P.chainComplex integerCoefficients.{0}).cycles 2)
    (hv : (P.chainComplex integerCoefficients.{0}).iCycles 2 v =
      (P.chainComplexπ integerCoefficients.{0}).f 2
        ((P.right.ιChainComplex (R := integerCoefficients) s).hom (ULift.up 1))) :
    simplicialEval a (P.homologyδ integerCoefficients.{0} 2 1 rfl
      ((P.chainComplex integerCoefficients.{0}).homologyπ 2 v)) =
      differential P.right ℤ 1 w s := by
  let R := integerCoefficients.{0}
  let S := P.chainComplexShortComplex R
  let z : SC (G := ℤ) P.right 2 :=
    ⟨differential P.right ℤ 1 w, differential_square P.right ℤ 1 w⟩
  have hz0 : (functional z).comp (S.f.f 2).hom = 0 := by
    change (functional z).comp ((SSet.chainComplexMap P.hom R).f 2).hom = 0
    rw [functional_restrict P.hom z]
    change (functionEquiv P.left ℤ 2).symm (pullback ℤ P.hom 2 (differential P.right ℤ 1 w)) = 0
    rw [hz, map_zero]
  obtain ⟨c, hc, hπ⟩ := exists_quotient_cocycle (P.shortExact_chainComplexShortComplex R)
    (functional z) (functional_closed z) hz0
  let p := (functionEquiv P.right ℤ 1).symm w
  have hp : complexDifferential S.X₂ ℤ 1 p = c.comp (S.g.f 2).hom := by
    rw [hπ]
    apply (functionEquiv P.right ℤ 2).injective
    change functionEquiv P.right ℤ 2 (integralDifferential P.right ℤ 1 p) =
      functionEquiv P.right ℤ 2 ((functionEquiv P.right ℤ 2).symm z.val)
    rw [functionEquiv_differential, LinearEquiv.apply_symm_apply]
    exact ((functionEquiv P.right ℤ 2).apply_symm_apply z.val).symm
  have hp' : p.comp (S.f.f 1).hom = functional a := by
    change p.comp ((SSet.chainComplexMap P.hom R).f 1).hom = _
    rw [← functionEquiv_symm_pullback]
    change (functionEquiv P.left ℤ 1).symm (pullback ℤ P.hom 1 w) = _
    rw [ha]
    rfl
  have hb := chainEval_boundary (P.shortExact_chainComplexShortComplex R) c hc p hp
    (functional a) (functional_closed a) hp' ((P.chainComplex R).homologyπ 2 v)
  refine hb.symm.trans ?_
  rw [chainEval_homologyπ, hv]
  refine (DFunLike.congr_fun hπ _).trans ?_
  exact functionEquiv_symm_generator P.right ℤ 2 z.val s

end
end IndexInterop
