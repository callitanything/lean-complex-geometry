module

public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import AtiyahSinger.Topology.SingularHomology

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AtiyahSinger
namespace IndexInterop
noncomputable section

universe u
variable (R : Type) [CommRing R] {X : Type u} [TopologicalSpace X] (A : Set X)

theorem subspace :
    singularSubspaceChains R A =
      SSet.chainComplexMap (TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of X) A)).hom (singularCoefficient.{u} R) := rfl

def relativeIso :
    relativeSingularChains R A ≅ (TopPair.ofSubset (X := TopCat.of X) A).singularChainComplex (singularCoefficient.{u} R) :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (singularSubspaceChains R A))
    ((TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of X) A)).isColimitCokernelCoforkChainComplex (singularCoefficient.{u} R))

theorem projection :
    relativeSingularChainsProjection R A ≫ (relativeIso R A).hom =
      (TopPair.ofSubset (X := TopCat.of X) A).singularChainComplexπ (singularCoefficient.{u} R) := by
  apply IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (singularSubspaceChains R A))
    ((TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of X) A)).isColimitCokernelCoforkChainComplex (singularCoefficient.{u} R))
    WalkingParallelPair.one

def relativeHomologyIso (n : ℕ) :
    relativeSingularHomology R A n ≅ (TopPair.ofSubset (X := TopCat.of X) A).singularHomology (singularCoefficient.{u} R) n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n).mapIso
    (relativeIso R A)

theorem homologyProjection (n : ℕ) :
    HomologicalComplex.homologyMap (relativeSingularChainsProjection R A) n ≫
        (relativeHomologyIso R A n).hom =
      (TopPair.ofSubset (X := TopCat.of X) A).singularHomologyπ (singularCoefficient.{u} R) n := by
  change _ ≫ HomologicalComplex.homologyMap (relativeIso R A).hom n = _
  rw [← HomologicalComplex.homologyMap_comp, projection]
  rfl

end

noncomputable section

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
  (o : TauCeti.HomologicalOrientation M E n) (hn : Module.finrank ℝ E = n)

def localIso (x : M) :
    TauCeti.localHomology (A := ModuleCat.{0} ℤ) (singularCoefficient ℤ) ({x} : Set M) n ≅
      singularCoefficient ℤ :=
  hn ▸ TauCeti.singularHomologyComplSingletonFinrankIso (singularCoefficient ℤ)
    (chartAt E x) (mem_chart_source E x)

def asGenerator (x : M) :
    ℤ ≃ₗ[ℤ] relativeSingularHomology ℤ ({x}ᶜ : Set M) n :=
  ((o x).property.linearEquiv (localIso hn x)).trans (relativeHomologyIso ℤ {x}ᶜ n).symm.toLinearEquiv

theorem asGenerator_one (x : M) :
    (relativeHomologyIso ℤ {x}ᶜ n).hom (asGenerator o hn x 1) = (o x).val := by
  change (relativeHomologyIso ℤ {x}ᶜ n).hom ((relativeHomologyIso ℤ {x}ᶜ n).inv
    ((o x).property.linearEquiv (localIso hn x) 1)) = _
  rw [Iso.inv_hom_id_apply]
  exact (o x).property.linearEquiv_apply_one _

variable [CompactSpace M]

theorem global_projects (x : M) :
    HomologicalComplex.homologyMap (relativeSingularChainsProjection ℤ ({x}ᶜ : Set M)) n
      (o.fundamentalClass hn) = asGenerator o hn x 1 := by
  apply (relativeHomologyIso ℤ {x}ᶜ n).toLinearEquiv.injective
  refine Eq.trans (ConcreteCategory.congr_hom (homologyProjection ℤ {x}ᶜ n)
    (o.fundamentalClass hn)) ?_
  refine Eq.trans (TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ
    (singularCoefficient ℤ) x (o.fundamentalClass hn)).symm ?_
  exact (o.singularHomologyToLocalHomology_fundamentalClass hn x).trans
    (asGenerator_one o hn x).symm


end
end IndexInterop
