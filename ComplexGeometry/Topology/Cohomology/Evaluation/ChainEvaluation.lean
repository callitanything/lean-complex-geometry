module

public import ANNS.ChapterII.SingularEdgeCover
public import ANNS.ChapterI.UCTSingular
public import ComplexGeometry.Topology.Homology.Singular.SingularCoordinates
public import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# Evaluation on representatives in integral chain complexes

Evaluate a cocycle on homology before passing to a quotient of cochains.
For singular cochains given as functions on simplices the result agrees
with the evaluation pairing used for the exponential class.
-/

@[expose] public noncomputable section

open CategoryTheory ANNS ANNS.AlgebraicTopology
open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open scoped Simplicial Classical

namespace ComplexGeometry.Singular

open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

variable {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} {G : Type} [AddCommGroup G] {n : ℕ}

/-- The homology functional induced by a cocycle. -/
def chainEval (z : K.X n →ₗ[ℤ] G) (hz : complexDifferential K G n z = 0) :
    K.homology n →ₗ[ℤ] G :=
  ANNS.ChainCohomology.evaluation K G n
    (Submodule.Quotient.mk (complexCyclesEquiv K G n ⟨z, hz⟩))

theorem chainEval_homologyπ (z : K.X n →ₗ[ℤ] G) (hz : complexDifferential K G n z = 0)
    (a : K.cycles n) :
    chainEval (K := K) z hz (K.homologyπ n a) = z (K.iCycles n a) := by
  simp only [chainEval, ANNS.ChainCohomology.evaluation, LinearMap.comp_apply,
    LinearMap.lcomp_apply, ANNS.ChainCohomology.homologyQuotientEquiv]
  have hh := ConcreteCategory.congr_hom ((K.sc n).π_moduleCatCyclesIso_hom) a
  simp only [ModuleCat.comp_apply] at hh
  change (K.sc n).moduleCatHomologyIso.toLinearEquiv (K.homologyπ n a) = _ at hh
  have he := congrArg (fun q ↦ (DualHomology.iota (M := G) (K.sc n).f.hom (K.sc n).g.hom
    (ANNS.ChainCohomology.boundary_comp K n)
    (Submodule.Quotient.mk (complexCyclesEquiv K G n ⟨z, hz⟩))) q) hh
  refine he.trans ?_
  have hi := DualHomology.iota_mk_mk (M := G) (K.sc n).f.hom (K.sc n).g.hom
    (ANNS.ChainCohomology.boundary_comp K n) (complexCyclesEquiv K G n ⟨z, hz⟩)
    ((K.sc n).moduleCatCyclesIso.hom a)
  refine hi.trans ?_
  have ha := ConcreteCategory.congr_hom ((K.sc n).moduleCatCyclesIso_hom_i) a
  change ((K.sc n).moduleCatCyclesIso.hom a).val = K.iCycles n a at ha
  exact congrArg z ha

theorem chainEval_map (f : K ⟶ L) (z : L.X n →ₗ[ℤ] G) (hz : complexDifferential L G n z = 0)
    (y : K.X n →ₗ[ℤ] G) (hy : complexDifferential K G n y = 0)
    (h : z.comp (f.f n).hom = y) (u : K.homology n) :
    chainEval (K := L) z hz (HomologicalComplex.homologyMap f n u) =
      chainEval (K := K) y hy u := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance u
  have hπ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f n) a
  simp only [ModuleCat.comp_apply] at hπ
  rw [hπ, chainEval_homologyπ, chainEval_homologyπ]
  have ha := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f n) a
  have hh := DFunLike.congr_fun h (K.iCycles n a)
  exact (congrArg z ha).trans hh

/-- Linear extension of a cocycle given on simplices. -/
def functional {S : SSet.{0}} (z : SC (G := G) S n) :
    (integerComplex S).X n →ₗ[ℤ] G :=
  (functionEquiv S G n).symm z.val

theorem functional_closed {S : SSet.{0}} (z : SC (G := G) S n) :
    complexDifferential (integerComplex S) G n (functional z) = 0 := by
  apply (functionEquiv S G (n+1)).injective
  rw [map_zero]
  change functionEquiv S G (n+1) (integralDifferential S G n ((functionEquiv S G n).symm z.val)) = 0
  rw [functionEquiv_differential, LinearEquiv.apply_symm_apply]
  exact z.property

theorem functional_restrict {S T : SSet.{0}} (f : S ⟶ T) (z : SC (G := G) T n) :
    (functional z).comp ((SSet.chainComplexMap f integerCoefficients.{0}).f n).hom =
      functional (restrict f n z) := by
  exact (functionEquiv_symm_pullback G f n z.val).symm

theorem evalSingular_ordinaryClass {X : Type} [TopologicalSpace X]
    (z : SC (G := G) (singularSet X) n) :
    evalSingular X G n (ordinaryClass (TopCat.of X) G n z) =
      chainEval (K := chains X) (functional z) (functional_closed z) := by
  let t : ANNS.Integral.NonnegativeCohomology.cycles
      (complexDifferential (integerComplex (singularSet X)) G) n := ⟨functional z, functional_closed z⟩
  have ht : (ANNS.Integral.NonnegativeCohomology.cyclesEquiv
      (integralDifferential (singularSet X) G) (differential (singularSet X) G)
      (functionEquiv (singularSet X) G) (functionEquiv_differential (singularSet X) G) n) t = z := by
    apply Subtype.ext
    exact (functionEquiv (singularSet X) G n).apply_symm_apply z.val
  have he := ANNS.Integral.NonnegativeCohomology.cohomologyEquiv_classOf
    (integralDifferential (singularSet X) G) (integralDifferential_square (singularSet X) G)
    (differential (singularSet X) G) (differential_square (singularSet X) G)
    (functionEquiv (singularSet X) G) (functionEquiv_differential (singularSet X) G) n t
  change functionCohomologyEquiv (singularSet X) G n _ = _ at he
  rw [ht] at he
  change ANNS.ChainCohomology.evaluation (chains X) G n
    (ordinaryCohomologyEquiv (singularSet X) G n _) = _
  change ANNS.ChainCohomology.evaluation (chains X) G n
    (complexCohomologyEquiv (integerComplex (singularSet X)) G n
      ((functionCohomologyEquiv (singularSet X) G n).symm
        (ANNS.Integral.NonnegativeCohomology.classOf (differential (singularSet X) G)
          (differential_square (singularSet X) G) n z))) = _
  rw [← he, LinearEquiv.symm_apply_apply]
  have hc := complexCohomologyEquiv_classOf (integerComplex (singularSet X)) G n t
  exact congrArg (ANNS.ChainCohomology.evaluation (chains X) G n) hc

end ComplexGeometry.Singular
