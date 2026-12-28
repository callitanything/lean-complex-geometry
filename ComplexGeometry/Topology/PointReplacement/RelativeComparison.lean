module

public import ComplexGeometry.Topology.Orientation.Product.RelativeTransport

/-!
# Relative homology under a modification supported on a closed set

Compare two successive enlargements of the subspace on the target.
The smaller enlargement comes from excision. Its inclusion into the
larger one lets us detect injectivity without a retraction of the smaller one.
-/

@[expose] public noncomputable section

open TauCeti Function Set Topology CategoryTheory Limits AlgebraicTopology
open scoped Topology

universe u v w

namespace ComplexGeometry.Singular

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

theorem subsetHom_enlarge (f : C(X,Y)) (h : MapsTo f S T)
    {U : Set X} {V : Set Y} (hs : S ⊆ U) (ht : T ⊆ V) (hu : MapsTo f U V) :
    subsetHom f h ≫ enlarge ht = enlarge hs ≫ subsetHom f hu := by
  have hd : MapsTo f S V := fun _ hx ↦ ht (h hx)
  exact (TopPair.ofSubsetMap_comp (TopCat.ofHom f) (TopCat.ofHom (ContinuousMap.id Y))
    h (show MapsTo (ContinuousMap.id Y) T V from ht) hd).symm.trans
      (TopPair.ofSubsetMap_comp (TopCat.ofHom (ContinuousMap.id X)) (TopCat.ofHom f)
        (show MapsTo (ContinuousMap.id X) S U from hs) hu hd)

theorem enlarge_comp {U V : Set X} (h : S ⊆ U) (k : U ⊆ V) :
    enlarge h ≫ enlarge k = enlarge (h.trans k) :=
  (TopPair.ofSubsetMap_comp (TopCat.ofHom (ContinuousMap.id X))
    (TopCat.ofHom (ContinuousMap.id X)) (show MapsTo (ContinuousMap.id X) S U from h)
    (show MapsTo (ContinuousMap.id X) U V from k) (h.trans k)).symm

omit [HasCoproducts.{w} A] in
theorem isIso_of_two_enlargements {P Q L N : A} (a : P ⟶ Q) (b : Q ⟶ L) (c : L ⟶ N)
    (hab : IsIso (a ≫ b)) (hbc : IsIso (b ≫ c)) : IsIso a := by
  have : Epi b := epi_of_epi a b
  have : Mono b := mono_of_mono b c
  have : IsIso b := isIso_of_mono_of_epi b
  exact IsIso.of_isIso_comp_right a b

theorem isIso_subsetHom_of_enlargements (f : C(X,Y)) (h : MapsTo f S T)
    {U : Set X} {V B : Set Y} (hs : S ⊆ U) (ht : T ⊆ V) (hv : V ⊆ B)
    (hu : MapsTo f U V) (n : ℕ)
    (he : IsIso (TopPair.singularHomologyMap (enlarge hs) R n))
    (hg : IsIso (TopPair.singularHomologyMap (enlarge (ht.trans hv)) R n))
    (hi : IsIso (TopPair.singularHomologyMap (subsetHom f hu) R n)) :
    IsIso (TopPair.singularHomologyMap (subsetHom f h) R n) := by
  apply isIso_of_two_enlargements _ (TopPair.singularHomologyMap (enlarge ht) R n)
    (TopPair.singularHomologyMap (enlarge hv) R n)
  · rw [← TopPair.singularHomologyMap_comp,subsetHom_enlarge f h hs ht hu,
      TopPair.singularHomologyMap_comp]
    infer_instance
  · rw [← TopPair.singularHomologyMap_comp,enlarge_comp]
    exact hg

end ComplexGeometry.Singular
