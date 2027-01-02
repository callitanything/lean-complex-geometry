module

import ComplexGeometry.Topology.Cohomology.Evaluation.BoundaryEvaluation
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import ComplexGeometry.Topology.Cohomology.Evaluation.ChainEvaluation

/-!
# Local evaluation on a map of simplicial pairs

A cocycle on the ambient space vanishes on the subspace and restricts
to a coboundary on the smaller space. Evaluate it by pairing the local
primitive with the connecting image in homology of the smaller pair.
-/

@[expose] public noncomputable section

open CategoryTheory ANNS ANNS.AlgebraicTopology
open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open scoped Simplicial Classical

namespace ComplexGeometry.Singular

open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

variable {G : Type} [AddCommGroup G] {n : ℕ} {P Q : SSetPair.{0}}

/-- Evaluation of a function cocycle on simplicial homology. -/
def simplicialEval {S : SSet.{0}} (z : SC (G := G) S n) :
    (integerComplex S).homology n →ₗ[ℤ] G :=
  chainEval (K := integerComplex S) (functional z) (functional_closed z)

theorem simplicialEval_of_boundary (f : Q ⟶ P)
    (z : SC (G := G) P.right (n+1)) (hz : pullback G P.hom (n+1) z.val = 0)
    (w : Cochain Q.right G n) (hw : differential Q.right G n w = pullback G f.right (n+1) z.val)
    (a : SC (G := G) Q.left n) (ha : pullback G Q.hom n w = a.val)
    (u : (integerComplex P.right).homology (n+1))
    (t : (Q.chainComplex integerCoefficients.{0}).homology (n+1))
    (h : P.homologyπ integerCoefficients.{0} (n+1) u =
      SSetPair.homologyMap f integerCoefficients.{0} (n+1) t) :
    simplicialEval z u = simplicialEval a (Q.homologyδ integerCoefficients.{0} (n+1) n rfl t) := by
  let R := integerCoefficients.{0}
  let PS := P.chainComplexShortComplex R
  let QS := Q.chainComplexShortComplex R
  let v := SSetPair.chainComplexMap f R
  have hz0 : (functional z).comp (PS.f.f (n+1)).hom = 0 := by
    change (functional z).comp ((SSet.chainComplexMap P.hom R).f (n+1)).hom = 0
    rw [functional_restrict P.hom z]
    change (functionEquiv P.left G (n+1)).symm (pullback G P.hom (n+1) z.val) = 0
    rw [hz, map_zero]
  obtain ⟨c, hc, hcπ⟩ := exists_quotient_cocycle (P.shortExact_chainComplexShortComplex R)
    (functional z) (functional_closed z) hz0
  let d := c.comp (v.f (n+1)).hom
  have hd : complexDifferential QS.X₃ G (n+1) d = 0 := by
    apply LinearMap.ext
    intro x
    have hm := ConcreteCategory.congr_hom (v.comm (n+2) (n+1)) x
    simp only [ModuleCat.comp_apply] at hm
    have hh := DFunLike.congr_fun hc (v.f (n+2) x)
    change c (v.f (n+1) (QS.X₃.d (n+2) (n+1) x)) = 0
    rw [← hm]
    exact hh
  have hn := ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).app R).naturality f
  have hn' := congrArg (fun k ↦ k.f (n+1)) hn
  simp only [HomologicalComplex.comp_f] at hn'
  have hdπ : d.comp (QS.g.f (n+1)).hom = functional (restrict f.right (n+1) z) := by
    rw [← functional_restrict]
    apply LinearMap.ext
    intro x
    have hx := ConcreteCategory.congr_hom hn' x
    simp only [ModuleCat.comp_apply] at hx
    change (P.chainComplexπ R).f (n+1) ((SSet.chainComplexMap f.right R).f (n+1) x) =
      v.f (n+1) ((Q.chainComplexπ R).f (n+1) x) at hx
    have hcz := DFunLike.congr_fun hcπ ((SSet.chainComplexMap f.right R).f (n+1) x)
    change c (v.f (n+1) (Q.chainComplexπ R |>.f (n+1) x)) = _
    rw [← hx]
    exact hcz
  let p := (functionEquiv Q.right G n).symm w
  have hp : complexDifferential QS.X₂ G n p = d.comp (QS.g.f (n+1)).hom := by
    rw [hdπ, ← functional_restrict]
    apply (functionEquiv Q.right G (n+1)).injective
    change functionEquiv Q.right G (n+1) (integralDifferential Q.right G n p) = _
    rw [functionEquiv_differential]
    rw [LinearEquiv.apply_symm_apply, hw]
    change pullback G f.right (n+1) z.val = (functionEquiv Q.right G (n+1))
      (((functionEquiv P.right G (n+1)).symm z.val).comp
        ((SSet.chainComplexMap f.right R).f (n+1)).hom)
    rw [← functionEquiv_symm_pullback, LinearEquiv.apply_symm_apply]
  have hp₁ : p.comp (QS.f.f n).hom = functional a := by
    change p.comp ((SSet.chainComplexMap Q.hom R).f n).hom = _
    rw [← functionEquiv_symm_pullback]
    change (functionEquiv Q.left G n).symm (pullback G Q.hom n w) = _
    rw [ha]
    rfl
  have hcMap := chainEval_map (P.chainComplexπ R) c hc (functional z) (functional_closed z) hcπ u
  have hdMap := chainEval_map v c hc d hd rfl t
  have hB := chainEval_boundary (Q.shortExact_chainComplexShortComplex R) d hd p hp
    (functional a) (functional_closed a) hp₁ t
  change chainEval (K := integerComplex P.right) (functional z) (functional_closed z) u = _
  rw [← hcMap, h, hdMap, hB]
  rfl

end ComplexGeometry.Singular
