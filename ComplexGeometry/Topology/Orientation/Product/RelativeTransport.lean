module

public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Transport of relative homology along inclusions and local isomorphisms
-/

@[expose] public noncomputable section

open TauCeti Function Set Topology CategoryTheory Limits AlgebraicTopology
open scoped Topology

universe u v w

namespace ComplexGeometry.Singular

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

abbrev subsetHom (f : C(X,Y)) (h : MapsTo f S T) :
    TopPair.ofSubset (X := TopCat.of X) S ⟶ TopPair.ofSubset (X := TopCat.of Y) T :=
  TopPair.ofSubsetMap (TopCat.ofHom f) h

abbrev enlarge {U : Set X} (h : S ⊆ U) :
    TopPair.ofSubset (X := TopCat.of X) S ⟶ TopPair.ofSubset (X := TopCat.of X) U :=
  subsetHom (ContinuousMap.id X) (show MapsTo (ContinuousMap.id X) S U from h)

theorem isIso_enlarge {U : Set X} (h : S ⊆ U) (e : ContinuousMap.HomotopyEquiv S U)
    (he : ∀ x, (e x : X) = x) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (enlarge h) R n) := by
  refine TopPair.isIso_singularHomologyMap_of_homotopyEquiv _
    (ContinuousMap.HomotopyEquiv.refl X) e ?_ ?_ R n
  · exact TopPair.ofSubsetMap_fst _ _
  · ext x
    unfold enlarge subsetHom
    apply Subtype.ext
    rw [TopPair.ofSubsetMap_snd_apply]
    exact (he x).symm

theorem isIso_excision_on_image (f : C(X,Y)) (h : MapsTo f S T)
    (hf : IsOpenEmbedding f) (hp : f ⁻¹' T ⊆ S) (hT : IsOpen T) (hr : Tᶜ ⊆ range f) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (subsetHom f h) R n) :=
  TopPair.isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding R
    (f := TopCat.ofHom f) hf h hp hT hr n

theorem isIso_excision_on_complement (f : C(X,Y)) (h : MapsTo f S T)
    (hp : f ⁻¹' T ⊆ S) (hS : IsOpen S) (hT : IsOpen T)
    {U : Set X} (hU : IsOpen U) (hu : Sᶜ ⊆ U)
    (hf : IsOpenEmbedding (fun x : U ↦ f x)) (hr : Tᶜ ⊆ f '' U) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (subsetHom f h) R n) := by
  let j : C(U,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  let W := j ⁻¹' S
  have hs : MapsTo j W S := mapsTo_preimage j S
  have ht : MapsTo (f.comp j) W T := h.comp hs
  have hsr : Sᶜ ⊆ range j := fun x hx ↦ ⟨⟨x,hu hx⟩,rfl⟩
  have htr : Tᶜ ⊆ range (f.comp j) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hr hy
    exact ⟨⟨x,hx⟩,rfl⟩
  have hjs := isIso_excision_on_image R j hs hU.isOpenEmbedding_subtypeVal
    (Subset.rfl) hS hsr n
  have hjt := isIso_excision_on_image R (f.comp j) ht hf
    (fun _ hx ↦ hp hx) hT htr n
  have he : subsetHom j hs ≫ subsetHom f h = subsetHom (f.comp j) ht :=
    (TopPair.ofSubsetMap_comp (TopCat.ofHom j) (TopCat.ofHom f) hs h ht).symm
  rw [← he,TopPair.singularHomologyMap_comp] at hjt
  exact IsIso.of_isIso_comp_left (TopPair.singularHomologyMap (subsetHom j hs) R n) _

end ComplexGeometry.Singular
