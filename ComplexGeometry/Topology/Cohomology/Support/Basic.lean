module

public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import ComplexGeometry.Topology.Homology.Singular.SimplicialChains

/-!
# Singular cohomology with support in a subset

We use the pair consisting of a space and the complement of the support.
All coefficients are abelian groups.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Set

namespace ComplexGeometry.Singular

abbrev Supported {X : Type} [TopologicalSpace X] (S : Set X)
    (M : ModuleCat.{0} ℤ) (n : ℕ) :=
  (TopPair.ofSubset (X := TopCat.of X) Sᶜ).singularCohomology integerCoefficients.{0} ℤ M n

namespace Supported

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {M N L : ModuleCat.{0} ℤ} {p q n : ℕ}
  {S T R : Set X} {A B D : Set Y} {K : Set Z}

def forget (a : Supported S M n) :
    (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ M n :=
  (TopPair.ofSubset (X := TopCat.of X) Sᶜ).singularCohomologyπ integerCoefficients.{0} ℤ M n a

def pullback (f : C(Y, X)) (hf : MapsTo f Aᶜ Sᶜ) (a : Supported S M n) : Supported A M n :=
  TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf) n a

theorem forget_pullback (f : C(Y, X)) (hf : MapsTo f Aᶜ Sᶜ) (a : Supported S M n) :
    forget (pullback f hf a) = TopCat.singularCohomologyMap (TopCat.ofHom f) n (forget a) :=
  TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap (TopCat.ofHom f) hf n a

theorem pullback_comp (f : C(Y, X)) (hf : MapsTo f Aᶜ Sᶜ)
    (g : C(Z, Y)) (hg : MapsTo g Kᶜ Aᶜ) (a : Supported S M n) :
    pullback (f.comp g) (hf.comp hg) a = pullback g hg (pullback f hf a) := by
  unfold pullback
  erw [TopPair.ofSubsetMap_comp (TopCat.ofHom g) (TopCat.ofHom f) hg hf (hf.comp hg),
    TopPair.singularCohomologyMap_comp_apply]

def restrict (U : Set X) (a : Supported S M n) :
    Supported (Subtype.val ⁻¹' S : Set U) M n :=
  pullback ⟨Subtype.val, continuous_subtypeVal⟩ (fun _ h ↦ h) a

theorem restrict_eq_excisionMap (U : Set X) :
    restrict (S := S) (M := M) (n := n) U =
      ⇑(TopPair.singularCohomologyMap (R := integerCoefficients.{0}) (k := ℤ) (M := M)
        (TopPair.excisionMap (X := TopCat.of X) U Sᶜ) n) := by
  rw [← TopPair.interPairMapOfSubset_eq_excisionMap, TopPair.interPairMapOfSubset_eq_ofSubsetMap]
  rfl

theorem injective_restrict {U : Set X} (hU : IsOpen U) (hS : IsClosed S) (h : S ⊆ U) :
    Function.Injective (restrict (S := S) (M := M) (n := n) U) := by
  rw [restrict_eq_excisionMap]
  exact TopPair.injective_singularCohomologyMap_excisionMap_of_isClosed_subset
    (X := TopCat.of X) hU hS h n

theorem surjective_restrict {U : Set X} (hU : IsOpen U) (hS : IsClosed S) (h : S ⊆ U) :
    Function.Surjective (restrict (S := S) (M := M) (n := n) U) := by
  rw [restrict_eq_excisionMap]
  exact TopPair.surjective_singularCohomologyMap_excisionMap_of_isClosed_subset
    (X := TopCat.of X) hU hS h n

theorem bijective_forget_univ :
    Function.Bijective (forget (S := (univ : Set X)) (M := M) (n := n)) := by
  let P := TopPair.ofSubset (X := TopCat.of X) (univ : Set X)ᶜ
  let : IsEmpty P.snd := ⟨fun x ↦ x.property (mem_univ _)⟩
  have := TopPair.isIso_singularCohomologyπ_of_isEmpty P integerCoefficients.{0} ℤ M n
  exact (ConcreteCategory.bijective_of_isIso (P.singularCohomologyπ integerCoefficients.{0} ℤ M n))

end Supported

end ComplexGeometry.Singular
