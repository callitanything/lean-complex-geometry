module

public import ComplexGeometry.Topology.Cohomology.Rational.CupCocycle

/-!
# A cochain primitive for a vanishing rational cup product
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology
open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial
open HomologicalComplex

variable {X : Type} [TopologicalSpace X]

theorem exists_cochain_of_ordinaryClass_zero {n : ℕ} {A : Type} [AddCommGroup A]
    (z : SC (G := A) (singularSet X) (n+1))
    (hz : ordinaryClass (TopCat.of X) A (n+1) z = 0) :
    ∃ w : Cochain (singularSet X) A n, differential (singularSet X) A n w = z.val := by
  have hc : scClass A _ (n+1) z = 0 := by
    apply (ordinaryCohomologyEquiv (singularSet X) A (n+1)).injective
    rw [map_zero]
    exact hz
  have hm := (Submodule.Quotient.mk_eq_zero _).mp hc
  change z ∈ (ANNS.Integral.NonnegativeCohomology.boundary
    (differential (singularSet X) A) (differential_square (singularSet X) A) n).range at hm
  obtain ⟨w, hw⟩ := hm
  exact ⟨w, congrArg Subtype.val hw⟩

theorem rationalCocycle_cup_one (a b : (rationalCochains X).cycles 1)
    (s : (singularSet X) _⦋2⦌) :
    (rationalCocycle (rationalCupCycles a b)).val s =
      (rationalCocycle a).val ((singularSet X).δ 2 s) *
      (rationalCocycle b).val ((singularSet X).δ 0 s) := by
  have hf : SimplexCategory.subinterval (n := 2) 0 1 (by decide) =
      SimplexCategory.δ (2 : Fin 3) := by ext i; fin_cases i <;> rfl
  have hb : SimplexCategory.subinterval (n := 2) 1 1 (by decide) =
      SimplexCategory.δ (0 : Fin 3) := by ext i; fin_cases i <;> rfl
  refine (rationalCocycle_cup_apply a b s).trans ?_
  rw [hf, hb]
  rfl

/-- Vanishing supplies a single primitive on all triangles, with first
factor on the front edge and second factor on the back edge. -/
theorem exists_cochain_of_rationalCup_zero {x y : RationalCohomology X 1}
    (h : rationalCup X 1 1 x y = 0) :
    ∃ (a b : SC (G := ℚ) (singularSet X) 1) (w : Cochain (singularSet X) ℚ 1),
      ordinaryClass (TopCat.of X) ℚ 1 a = rationalCochainEquiv X 1 x ∧
      ordinaryClass (TopCat.of X) ℚ 1 b = rationalCochainEquiv X 1 y ∧
      ∀ s, differential (singularSet X) ℚ 1 w s =
        a.val ((singularSet X).δ 2 s) * b.val ((singularSet X).δ 0 s) := by
  obtain ⟨a,rfl⟩ := moduleCat_homologyπ_surjective (rationalCochains X) 1 x
  obtain ⟨b,rfl⟩ := moduleCat_homologyπ_surjective (rationalCochains X) 1 y
  rw [rationalCup_homologyπ] at h
  obtain ⟨w,hw⟩ := exists_cochain_of_ordinaryClass_zero
    (rationalCocycle (rationalCupCycles a b)) (by rw [ordinaryClass_rationalCocycle, h, map_zero])
  refine ⟨_,_,w,ordinaryClass_rationalCocycle a,ordinaryClass_rationalCocycle b,fun s ↦ ?_⟩
  exact (congrFun hw s).trans (rationalCocycle_cup_one a b s)

end ComplexGeometry.Singular
