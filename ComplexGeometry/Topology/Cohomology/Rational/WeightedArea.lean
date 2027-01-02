module

public import ComplexGeometry.Algebra.Period.Area
import ComplexGeometry.Topology.Cohomology.Rational.AreaRepresentative
public import ComplexGeometry.Topology.Cohomology.Rational.ComplexCombination
public import ComplexGeometry.Topology.Cohomology.Rational.Cup
public import ComplexGeometry.Topology.Cohomology.Rational.OrdinaryCocycles
import ComplexGeometry.Topology.Cohomology.Cech.CupPrimitive

/-!
# Summing primitives of rational cup corrections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial ComplexConjugate
open HomologicalComplex

variable {X I : Type} [TopologicalSpace X] [Fintype I]

theorem differential_periodArea (w : I → I → Cochain (singularSet X) ℚ 1) (z : I → ℂ)
    (s : (singularSet X) _⦋2⦌) :
    differential (singularSet X) ℝ 1 (fun t ↦ periodArea (fun i j ↦ w i j t) z) s =
      periodArea (fun i j ↦ differential (singularSet X) ℚ 1 (w i j) s) z := by
  simp only [differential_one_apply,periodArea,Rat.cast_add,Rat.cast_sub,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]

/-- The constant terms in the cup corrections cancel under a single
real quadratic relation. -/
theorem exists_area_witness (Q : RationalCohomology X 2 ≃ₗ[ℚ] ℚ)
    (a : I → (rationalCochains X).cycles 1) (z : I → ℂ)
    (h : periodArea (fun i j ↦ Q (rationalCup X 1 1 ((rationalCochains X).homologyπ 1 (a i))
      ((rationalCochains X).homologyπ 1 (a j)))) z = 0) :
    ∃ w : Cochain (singularSet X) ℝ 1, ∀ s, differential (singularSet X) ℝ 1 w s =
      ((complexCombination (fun i ↦ rationalCocycle (a i)) z).val ((singularSet X).δ 0 s) *
        conj ((complexCombination (fun i ↦ rationalCocycle (a i)) z).val
          ((singularSet X).δ 2 s))).im := by
  obtain ⟨v,hv⟩ := moduleCat_homologyπ_surjective (rationalCochains X) 2 (Q.symm 1)
  choose w hw using fun i j ↦ exists_cup_correction Q v hv (a i) (a j)
  refine ⟨fun t ↦ periodArea (fun i j ↦ w i j t) z,fun s ↦ ?_⟩
  rw [differential_periodArea]
  simp_rw [hw]
  rw [periodArea_sub_mul, h, zero_mul,sub_zero,periodArea_product,
    complexCombination_apply,complexCombination_apply]

end ComplexGeometry.Singular
