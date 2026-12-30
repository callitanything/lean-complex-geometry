module

public import ComplexGeometryHRR.GeneratorPair
public import ComplexGeometryHRR.KroneckerPair
public import AtiyahSinger.Topology.CompactSupportCohomology
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.CategoryTheory.Linear.Int

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AtiyahSinger

namespace IndexInterop

variable {M E : Type} [TopologicalSpace M] {n : ℕ}

theorem pairing_support (R : Type) [CommRing R] (K : Compacts M)
    (b : relativeSingularCohomology R ((K : Set M)ᶜ) n) (c : singularHomology R M n) :
    ((TopCat.of M).singularHomology₀ε (singularCoefficient R)
      (relativeSingularCapProduct R ((K : Set M)ᶜ) n 0 b (toPair R n ((K : Set M)ᶜ) c))).down =
      pairing R n (compactSupportCohomologyToOrdinary R M n
        (compactSupportCohomologyClass R M K n b)) c := by
  have hc : compactSupportCohomologyClass R M K n ≫ compactSupportCohomologyToOrdinary R M n =
      relativeSingularCohomologyToOrdinary R ((K : Set M)ᶜ) n := colimit.ι_desc _ _
  have he := ConcreteCategory.congr_hom hc b
  rw [ModuleCat.comp_apply] at he
  rw [he]
  exact congrArg ULift.down (relative_cap R n _ b c)

/-- Changing the integer-linear structure preserves Kronecker evaluation. -/
private theorem singularKronecker_int_heq (X : Type) [TopologicalSpace X] (d : ℕ)
    (l₁ l₂ : Linear ℤ (ModuleCat.{0} ℤ)) :
    HEq
      (letI := l₁
       fun (a : (TopCat.of X).singularCohomology (singularCoefficient ℤ) ℤ (singularCoefficient ℤ) d)
           (c : singularHomology ℤ X d) ↦
         (((TopCat.of X).singularKronecker ℤ d a).hom c).down)
      (letI := l₂
       fun (a : (TopCat.of X).singularCohomology (singularCoefficient ℤ) ℤ (singularCoefficient ℤ) d)
           (c : singularHomology ℤ X d) ↦
         (((TopCat.of X).singularKronecker ℤ d a).hom c).down) := by
  cases Subsingleton.elim l₁ l₂
  rfl

private theorem singularKronecker_int_eq (X : Type) [TopologicalSpace X] (d : ℕ) :
    (letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
     fun (a : (TopCat.of X).singularCohomology (singularCoefficient ℤ) ℤ (singularCoefficient ℤ) d)
           (c : singularHomology ℤ X d) ↦
       (((TopCat.of X).singularKronecker ℤ d a).hom c).down) =
    (letI : Linear ℤ (ModuleCat.{0} ℤ) := Linear.preadditiveIntLinear
     fun (a : (TopCat.of X).singularCohomology (singularCoefficient ℤ) ℤ (singularCoefficient ℤ) d)
           (c : singularHomology ℤ X d) ↦
       (((TopCat.of X).singularKronecker ℤ d a).hom c).down) :=
  eq_of_heq (singularKronecker_int_heq X d ModuleCat.instLinear Linear.preadditiveIntLinear)

variable [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [CompactSpace M]
  (o : TauCeti.HomologicalOrientation M E n) (hn : Module.finrank ℝ E = n)

theorem pairing_fundamental (a : singularCohomology ℤ M n) :
    pairing ℤ n a (o.fundamentalClass hn) =
      (o.evalFundamentalClass hn (singularCoefficient ℤ) (ContinuousMap.id M) a).down := by
  have hmap := congrArg (fun c : singularHomology ℤ M n ↦ pairing ℤ n a c)
    (o.mapFundamentalClass_id hn).symm
  have hcmp := congrFun (congrFun (singularKronecker_int_eq M n) a)
    (o.mapFundamentalClass hn (ContinuousMap.id M))
  have heval := congrArg ULift.down
    (o.evalFundamentalClass_apply hn (singularCoefficient ℤ) (ContinuousMap.id M) a)
  exact hmap.trans (hcmp.trans heval.symm)

end IndexInterop
