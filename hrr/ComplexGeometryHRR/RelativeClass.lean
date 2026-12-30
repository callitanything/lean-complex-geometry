module

public import ComplexGeometryHRR.GeneratorPair
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import AtiyahSinger.Topology.RelativeSingularCohomology
public import AtiyahSinger.Topology.SingularHomology

@[expose] public section

open CategoryTheory Opposite AtiyahSinger
namespace IndexInterop
noncomputable section

universe u
variable (R : Type) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y}

def subsetMap (f : C(X,Y)) (hf : Set.MapsTo f A B) :
    TopPair.ofSubset (X := TopCat.of X) A ⟶ TopPair.ofSubset (X := TopCat.of Y) B :=
  TopPair.ofSubsetMap (TopCat.ofHom f) hf

theorem relative_natural (f : C(X,Y)) (hf : Set.MapsTo f A B) :
    relativeSingularChainsMap R f hf ≫ (relativeIso R B).hom =
      (relativeIso R A).hom ≫ TopPair.singularChainComplexMap (subsetMap f hf) (singularCoefficient R) := by
  apply (cancel_epi (relativeSingularChainsProjection R A)).mp
  have hmap : relativeSingularChainsProjection R A ≫ relativeSingularChainsMap R f hf =
      (singularChainsFunctor R).map (TopCat.ofHom f) ≫ relativeSingularChainsProjection R B := by
    simp [relativeSingularChainsProjection, relativeSingularChainsMap]
  rw [← Category.assoc, hmap, Category.assoc, projection, ← Category.assoc, projection]
  have h := TopPair.singularChainComplexπ_pair_naturality (subsetMap f hf) (singularCoefficient R)
  rw [subsetMap, TopPair.ofSubsetMap_fst] at h
  exact h

abbrev dualH (n : ℕ) := singularCochainDualFunctor.{u} R ⋙
  HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) n

def relativeCohomologyIso (A : Set X) (n : ℕ) :
    (TopPair.ofSubset (X := TopCat.of X) A).singularCohomology (singularCoefficient.{u} R)
      R (singularCoefficient.{u} R) n ≅ relativeSingularCohomology R A n :=
  (dualH.{u} R n).mapIso (relativeIso R A).op

theorem forget_relative (A : Set X) (n : ℕ) :
    (relativeCohomologyIso R A n).hom ≫ relativeSingularCohomologyToOrdinary R A n =
      (TopPair.ofSubset (X := TopCat.of X) A).singularCohomologyπ (singularCoefficient.{u} R)
        R (singularCoefficient.{u} R) n := by
  change (dualH.{u} R n).map (relativeIso R A).hom.op ≫
    (dualH.{u} R n).map (relativeSingularChainsProjection R A).op = _
  rw [← Functor.map_comp, ← op_comp, projection]
  rfl

theorem pull_relative (f : C(X,Y)) (hf : Set.MapsTo f A B) (n : ℕ) :
    (relativeCohomologyIso R B n).hom ≫ relativeSingularCohomologyPullback R f hf n =
      TopPair.singularCohomologyMap (subsetMap f hf) n ≫ (relativeCohomologyIso R A n).hom := by
  let F := dualH.{u} R n
  change F.map (relativeIso R B).hom.op ≫ F.map (relativeSingularChainsMap R f hf).op =
    F.map (TopPair.singularChainComplexMap (subsetMap f hf) (singularCoefficient R)).op ≫
    F.map (relativeIso R A).hom.op
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, relative_natural]

end
end IndexInterop
