module

import ComplexGeometry.Topology.Cohomology.Rational.RestrictedClasses
public import ComplexGeometry.Topology.Cohomology.Rational.Cup
public import ComplexGeometry.Topology.Cohomology.Rational.OrdinaryCocycles

/-!
# The rational cup product on singular simplices
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology
open HomologicalComplex MonoidalCategory
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial
open TauCeti.ChainComplex

variable {X : Type} [TopologicalSpace X] {p q : ℕ}
  (a : (rationalCochains X).cycles p) (b : (rationalCochains X).cycles q)

/-- The cocycle product for the diagonal and pairing used by `rationalCup`. -/
def rationalCupCycles : (rationalCochains X).cycles (p+q) :=
  cupCycles ℚ ((TopCat.of X).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℚ ℚ)).inv)
    (λ_ (ModuleCat.of ℚ ℚ)).hom p q (p+q) rfl a b

theorem rationalCup_homologyπ :
    rationalCup X p q ((rationalCochains X).homologyπ p a) ((rationalCochains X).homologyπ q b) =
      (rationalCochains X).homologyπ (p+q) (rationalCupCycles a b) := by
  rw [rationalCup, TauCeti.singularCup_def]
  exact cup_homologyπ ((TopCat.of X).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℚ ℚ)).inv)
    (λ_ (ModuleCat.of ℚ ℚ)).hom p q (p+q) rfl a b

theorem rationalCocycle_cup_apply (s : (singularSet X) _⦋p+q⦌) :
    (rationalCocycle (rationalCupCycles a b)).val s =
      (rationalCocycle a).val ((singularSet X).map
        (SimplexCategory.subinterval 0 p (by omega)).op s) *
      (rationalCocycle b).val ((singularSet X).map
        (SimplexCategory.subinterval p q (by omega)).op s) := by
  rw [rationalCocycle_apply, rationalCocycle_apply, rationalCocycle_apply]
  let f : ((singularSet X).chainComplex (ModuleCat.of ℚ ℚ)).X p ⟶ ModuleCat.of ℚ ℚ :=
    (rationalCochains X).iCycles p a
  let g : ((singularSet X).chainComplex (ModuleCat.of ℚ ℚ)).X q ⟶ ModuleCat.of ℚ ℚ :=
    (rationalCochains X).iCycles q b
  have hi := iCycles_cupCycles
    ((TopCat.of X).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℚ ℚ)).inv)
    (λ_ (ModuleCat.of ℚ ℚ)).hom p q (p+q) rfl a b
  refine (congrArg (fun h : ((singularSet X).chainComplex (ModuleCat.of ℚ ℚ)).X (p+q) ⟶
      ModuleCat.of ℚ ℚ ↦ h ((singularSet X).ιChainComplex (R := ModuleCat.of ℚ ℚ) s 1)) hi).trans ?_
  have he := ConcreteCategory.congr_hom
    ((TopCat.of X).ιChainComplex_alexanderWhitneyDiagonal_f_tensorCochain
      (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom p q (p+q) rfl f g s) 1
  rw [cupCochain_apply]
  exact he

end ComplexGeometry.Singular
