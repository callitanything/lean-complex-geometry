module

public import ComplexGeometry.Topology.Cohomology.Support.Basic
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative

/-!
# Products with intersecting closed supports
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Set
open scoped MonoidalCategory

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace ComplexGeometry.Singular.Supported

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {M N L : ModuleCat.{0} ℤ} {p q n : ℕ}
  {S T R : Set X} {A B D : Set Y} {K : Set Z}

variable (μ : M ⊗ N ⟶ L) (hpq : p + q = n)

omit [TopologicalSpace X] in
theorem compl_subset (h : S ∩ T ⊆ R) : Rᶜ ⊆ Sᶜ ∪ Tᶜ := by
  rw [← compl_inter]
  exact compl_subset_compl.mpr h

/-- The output support may contain the intersection strictly. -/
def cup (hS : IsClosed S) (hT : IsClosed T) (h : S ∩ T ⊆ R)
    (a : Supported S M p) (b : Supported T N q) : Supported R L n :=
  TopCat.singularRelativeCupPullback ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv μ
    (𝟙 (TopCat.of X)) (𝟙 (TopCat.of X)) hS.isOpen_compl hT.isOpen_compl
    (Z := Rᶜ) (compl_subset h) p q n hpq a b

theorem forget_cup (hS : IsClosed S) (hT : IsClosed T) (h : S ∩ T ⊆ R)
    (a : Supported S M p) (b : Supported T N q) :
    forget (cup μ hpq hS hT h a b) =
      (TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv μ p q n hpq
        (forget a) (forget b) := by
  unfold cup forget
  erw [TopCat.singularCohomologyπ_singularRelativeCupPullback, TopCat.singularCohomologyMap_id,
    TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply, ConcreteCategory.id_apply]

theorem pullback_cup (hS : IsClosed S) (hT : IsClosed T) (h : S ∩ T ⊆ R)
    (f : C(Y, X)) (hA : IsClosed A) (hB : IsClosed B) (h' : A ∩ B ⊆ D)
    (ha : MapsTo f Aᶜ Sᶜ) (hb : MapsTo f Bᶜ Tᶜ) (hd : MapsTo f Dᶜ Rᶜ)
    (a : Supported S M p) (b : Supported T N q) :
    pullback f hd (cup μ hpq hS hT h a b) =
      cup μ hpq hA hB h' (pullback f ha a) (pullback f hb b) := by
  have hD : Dᶜ ⊆ f ⁻¹' Sᶜ ∪ f ⁻¹' Tᶜ := fun _ hx ↦ compl_subset h (hd hx)
  refine (TopCat.singularCohomologyMap_singularRelativeCupPullback ℤ
    (ModuleCat.uliftTensorSelfIso ℤ).inv μ (𝟙 (TopCat.of X)) (𝟙 (TopCat.of X))
    hS.isOpen_compl hT.isOpen_compl (Z := Rᶜ) (compl_subset h) (TopCat.ofHom f)
    (Z' := Dᶜ) hd hD p q n hpq a b).trans ?_
  exact (TopCat.singularRelativeCupPullback_singularCohomologyMap ℤ
    (ModuleCat.uliftTensorSelfIso ℤ).inv μ (𝟙 (TopCat.of Y)) (𝟙 (TopCat.of Y))
    (TopCat.ofHom f) (TopCat.ofHom f) hS.isOpen_compl hT.isOpen_compl
    hA.isOpen_compl hB.isOpen_compl ha hb (Z := Dᶜ) (compl_subset h') hD
    p q n hpq a b).symm

end ComplexGeometry.Singular.Supported
