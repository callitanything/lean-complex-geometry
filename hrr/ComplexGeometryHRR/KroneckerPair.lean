module

public import AtiyahSinger.Topology.RelativeEvaluationRationalization
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import AtiyahSinger.Topology.SingularHomologyEvaluationNaturality
public import AtiyahSinger.Topology.SingularHomologyEvaluation

@[expose] public section

open CategoryTheory Opposite AtiyahSinger
open TauCeti.ChainComplex

namespace IndexInterop

universe u
variable (R : Type) [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem kronecker_agrees
    (a : ((singularCochainDualFunctor R).obj (op C)).homology n) (c : C.homology n) :
    singularCochainHomologyEvaluation R C n a c =
      (kronecker R C (singularCoefficient R) n a).hom c := by
  let D := (singularCochainDualFunctor R).obj (op C)
  obtain ⟨u, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective D n a
  obtain ⟨v, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective C n c
  let S := C.sc n
  let T := D.sc n
  have h := singularCochainHomologyEvaluation_cycleClass R C n
    (T.moduleCatCyclesIso.hom u) (S.moduleCatCyclesIso.hom v)
  have hu := ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_π (T.moduleCatCyclesIso.hom u)
  have hv := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_π (S.moduleCatCyclesIso.hom v)
  rw [ModuleCat.comp_apply, Iso.hom_inv_id_apply] at hu hv
  have eu : (T.moduleCatCyclesIso.hom u).val = D.iCycles n u :=
    ConcreteCategory.congr_hom T.moduleCatCyclesIso_hom_i u
  have ev : (S.moduleCatCyclesIso.hom v).val = C.iCycles n v :=
    ConcreteCategory.congr_hom S.moduleCatCyclesIso_hom_i v
  have z := ConcreteCategory.congr_hom
    (kronecker_homologyπ (k := R) (X := C) (Y := singularCoefficient R) n u) v
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at z
  refine Eq.trans ?_ (Eq.trans h ?_)
  · exact congrArg₂ (fun f z ↦ singularCochainHomologyEvaluation R C n f z) hu hv
  · change ((show C.X n ⟶ singularCoefficient R from (T.moduleCatCyclesIso.hom u).val)
      (S.moduleCatCyclesIso.hom v).val) = _
    rw [eu, ev]
    exact z.symm

variable {X : Type u} [TopologicalSpace X]

noncomputable def toPair (A : Set X) : singularHomology R X n ⟶ relativeSingularHomology R A n :=
  HomologicalComplex.homologyMap (relativeSingularChainsProjection R A) n

theorem toPair_inclusion (A B : Set X) (h : A ⊆ B) :
    toPair R n A ≫ relativeSingularHomologyInclusion R A B h n = toPair R n B := by
  unfold toPair relativeSingularHomologyInclusion relativeSingularHomologyMap
  rw [← HomologicalComplex.homologyMap_comp]
  simp [relativeSingularChainsMap, relativeSingularChainsProjection]
  exact congrArg (fun f : singularChains R X ⟶ relativeSingularChains R B ↦
    HomologicalComplex.homologyMap f n) (Category.id_comp _)

theorem relative_evaluation (A : Set X)
    (a : relativeSingularCohomology R A n) (z : singularHomology R X n) :
    singularCochainHomologyEvaluation R (relativeSingularChains R A) n a (toPair R n A z) =
      ((TopCat.of X).singularKronecker R n (relativeSingularCohomologyToOrdinary R A n a)).hom z := by
  rw [TopCat.singularKronecker_def]
  exact (singularCochainHomologyEvaluation_naturality R _ _
    (relativeSingularChainsProjection R A) n a z).trans
      (kronecker_agrees R (singularChains R X) n _ z)

theorem relative_cap (A : Set X)
    (a : relativeSingularCohomology R A n) (z : singularHomology R X n) :
    (TopCat.of X).singularHomology₀ε (singularCoefficient R)
        (relativeSingularCapProduct R A n 0 a (toPair R n A z)) =
      ((TopCat.of X).singularKronecker R n (relativeSingularCohomologyToOrdinary R A n a)).hom z :=
  (relativeSingularCapProduct_augmentation R A n a (toPair R n A z)).trans
    (relative_evaluation R n A a z)


/-- Keep the comparison between the two chain models generic in R.
This avoids repeating it inside concrete coefficient-change proofs. -/
noncomputable def pairing (a : singularCohomology R X n) (c : singularHomology R X n) : R :=
  (((TopCat.of X).singularKronecker R n a).hom c).down

theorem pairing_kronecker (a : singularCohomology R X n) (c : singularHomology R X n) :
    pairing R n a c = (((TopCat.of X).singularKronecker R n a).hom c).down := rfl

theorem pairing_relative (A : Set X)
    (a : relativeSingularCohomology R A n) (z : singularHomology R X n) :
    (singularCochainHomologyEvaluation R (relativeSingularChains R A) n a (toPair R n A z)).down =
      pairing R n (relativeSingularCohomologyToOrdinary R A n a) z :=
  congrArg ULift.down (relative_evaluation R n A a z)


local notation "res" => ModuleCat.restrictScalars (Int.castRingHom ℚ)

theorem toPair_rational (A : Set X) :
    toPair ℤ n A ≫ relativeSingularHomologyRationalization A n =
      singularHomologyRationalization X n ≫ (res).map (toPair ℚ n A) := by
  let π := relativeSingularChainsProjection ℚ A
  have hπ : relativeSingularChainsProjection ℤ A ≫ relativeSingularChainsRationalization A =
      singularChainsRationalization X ≫
        (Functor.mapHomologicalComplex res (ComplexShape.down ℕ)).map π :=
    Classical.choose_spec (existsUnique_relativeSingularChainsRationalization A).exists
  unfold toPair relativeSingularHomologyRationalization singularHomologyRationalization
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, hπ,
    HomologicalComplex.homologyMap_comp, Category.assoc, Category.assoc]
  exact congrArg (fun f ↦ HomologicalComplex.homologyMap (singularChainsRationalization X) n ≫ f)
    (ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).map π)
      res)

theorem pairing_rational (a : singularCohomology ℤ X n) (c : singularHomology ℤ X n) :
    pairing ℚ n (singularCohomologyRationalization X n a)
      (singularHomologyRationalization X n c) = (pairing ℤ n a c : ℚ) := by
  let A := (∅ : Set X)
  let := isIso_relativeSingularCohomologyToOrdinary_empty ℤ X n
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (relativeSingularCohomologyToOrdinary ℤ A n)).mp
    inferInstance a
  have he := singularCochainHomologyEvaluation_rationalization A n b (toPair ℤ n A c)
  have hc : relativeSingularHomologyRationalization A n (toPair ℤ n A c) =
      toPair ℚ n A (singularHomologyRationalization X n c) :=
    ConcreteCategory.congr_hom (toPair_rational n A) c
  rw [hc, pairing_relative ℤ n A b c] at he
  have eq := pairing_relative ℚ n A (relativeSingularCohomologyRationalization A n b)
    (singularHomologyRationalization X n c)
  rw [relativeSingularCohomologyRationalization_toOrdinary]
  exact eq.symm.trans he

end IndexInterop
