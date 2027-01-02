module

import ComplexGeometry.Topology.Cohomology.Rational.CupWitness
public import ComplexGeometry.Topology.Cohomology.Rational.Cup
public import ComplexGeometry.Topology.Cohomology.Rational.OrdinaryCocycles
import ComplexGeometry.Topology.Cohomology.Rational.RestrictedClasses

/-!
# A common representative for degree two products
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial ComplexConjugate
open HomologicalComplex

variable {X : Type} [TopologicalSpace X]

theorem rationalCocycle_sub_smul_apply {n : ℕ} (a b : (rationalCochains X).cycles n)
    (c : ℚ) (s : (singularSet X) _⦋n⦌) :
    (rationalCocycle (a - c • b)).val s =
      (rationalCocycle a).val s - c * (rationalCocycle b).val s := by
  simp only [rationalCocycle_apply,map_sub,map_smul]
  rfl

/-- Each rational product differs from the corresponding multiple of
the chosen degree two cocycle by a coboundary. -/
theorem exists_cup_correction (Q : RationalCohomology X 2 ≃ₗ[ℚ] ℚ)
    (v : (rationalCochains X).cycles 2)
    (hv : (rationalCochains X).homologyπ 2 v = Q.symm 1)
    (a b : (rationalCochains X).cycles 1) :
    ∃ w : Cochain (singularSet X) ℚ 1, ∀ s, differential (singularSet X) ℚ 1 w s =
      (rationalCocycle a).val ((singularSet X).δ 2 s) *
      (rationalCocycle b).val ((singularSet X).δ 0 s) -
      Q (rationalCup X 1 1 ((rationalCochains X).homologyπ 1 a)
        ((rationalCochains X).homologyπ 1 b)) * (rationalCocycle v).val s := by
  rw [rationalCup_homologyπ]
  let p := rationalCupCycles a b
  let q := Q ((rationalCochains X).homologyπ 2 p)
  have hz : (rationalCochains X).homologyπ 2 (p - q • v) = 0 := by
    apply Q.injective
    rw [map_sub,map_smul,hv,map_zero,map_sub,map_smul,LinearEquiv.apply_symm_apply,
      smul_eq_mul,mul_one,sub_self]
  obtain ⟨w, hw⟩ := exists_cochain_of_ordinaryClass_zero (rationalCocycle (p - q • v))
    (by rw [ordinaryClass_rationalCocycle,hz,map_zero])
  refine ⟨w, fun s ↦ (congrFun hw s).trans ?_⟩
  rw [rationalCocycle_sub_smul_apply]
  unfold p
  rw [rationalCocycle_cup_one]

end ComplexGeometry.Singular
