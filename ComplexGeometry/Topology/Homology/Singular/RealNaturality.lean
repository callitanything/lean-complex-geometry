module

public import ComplexGeometry.Topology.Homology.Singular.RealCoefficients
public import ComplexGeometry.Topology.Homology.Singular.SingularPairing

/-!
# Naturality of the map to real coefficients

Extending coefficients from the integers to the real numbers commutes with
the maps induced by continuous maps.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex Simplicial
open scoped MonoidalCategory

namespace ComplexGeometry.Singular

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem restrictScalarsChainMap_natural (f : TopCat.of X ⟶ TopCat.of Y) :
    SSet.chainComplexMap (TopCat.toSSet.map f) integerCoefficients.{0} ≫
      (TopCat.of Y).restrictScalarsChainMap (Int.castRingHom ℝ) realUnit =
    (TopCat.of X).restrictScalarsChainMap (Int.castRingHom ℝ) realUnit ≫
      ((ModuleCat.restrictScalars (Int.castRingHom ℝ)).mapHomologicalComplex _).map
        (SSet.chainComplexMap (TopCat.toSSet.map f) (𝟙_ (ModuleCat.{0} ℝ))) := by
  ext n : 1
  apply SSet.chainComplex_hom_ext
  intro σ
  simp only [HomologicalComplex.comp_f,Functor.mapHomologicalComplex_map_f]
  rw [SSet.ι_chainComplexMap_f_assoc,TopCat.ιChainComplex_restrictScalarsChainMap_f,
    TopCat.ιChainComplex_restrictScalarsChainMap_f_assoc,← Functor.map_comp,
    SSet.ι_chainComplexMap_f]

theorem realHomologyMap_natural (f : C(X,Y)) (n : ℕ) (c : IntegralHomology X n) :
    realHomologyMap Y n (IntegralHomology.map f n c) =
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).map
        (TopCat.ofHom f)).hom (realHomologyMap X n c) := by
  let F := ModuleCat.restrictScalars (Int.castRingHom ℝ)
  let φ := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (𝟙_ (ModuleCat.{0} ℝ))
  let I := F.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.down ℕ) n
  have h₁ := congrArg (fun g ↦ homologyMap g n) (restrictScalarsChainMap_natural (TopCat.ofHom f))
  simp only [homologyMap_comp] at h₁
  have h₂ := I.hom.naturality φ
  have h : homologyMap (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
        integerCoefficients.{0}) n ≫
      (TopCat.of Y).restrictScalarsHomologyMap (Int.castRingHom ℝ) realUnit n =
      (TopCat.of X).restrictScalarsHomologyMap (Int.castRingHom ℝ) realUnit n ≫
        F.map (homologyMap φ n) := by
    rw [TopCat.restrictScalarsHomologyMap_eq,TopCat.restrictScalarsHomologyMap_eq]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)
  exact ConcreteCategory.congr_hom h c
end ComplexGeometry.Singular
