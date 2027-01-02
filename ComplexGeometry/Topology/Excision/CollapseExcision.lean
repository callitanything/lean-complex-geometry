module

import ComplexGeometry.Topology.PointReplacement.RelativeComparison
public import Mathlib.Topology.Homotopy.Contractible
public import ComplexGeometry.Topology.Orientation.Product.RelativeTransport

/-!
# Relative homology of collapsing a closed subset to one point

The closed subset must have arbitrarily small neighborhoods in which its
inclusion is a homotopy equivalence. A single contractible neighborhood
of the image point suffices.
-/

@[expose] public noncomputable section

open TauCeti Function Set Topology CategoryTheory Limits AlgebraicTopology
open scoped Topology

universe u v w

namespace ComplexGeometry.Singular

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

theorem isIso_enlarge_singleton {a : Y} (ha : a ∈ T) (hc : ContractibleSpace T) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (enlarge (singleton_subset_iff.mpr ha)) R n) := by
  let j := ContinuousMap.inclusion (singleton_subset_iff.mpr ha)
  let r := ContinuousMap.const T (⟨a,rfl⟩ : ({a} : Set Y))
  have hl : (r.comp j).Homotopic (ContinuousMap.id _) := by
    have he : r.comp j = ContinuousMap.id _ := Subsingleton.elim _ _
    rw [he]
  have hr : (j.comp r).Homotopic (ContinuousMap.id T) := by
    obtain ⟨y,h⟩ := id_nullhomotopic T
    exact (h.comp (ContinuousMap.Homotopic.refl (j.comp r))).trans h.symm
  let e : ContinuousMap.HomotopyEquiv ({a} : Set Y) T := ⟨j,r,hl,hr⟩
  exact isIso_enlarge R _ e (fun _ ↦ rfl) n

theorem preimage_image_of_collapse {a : Y} (f : C(X,Y)) (hs : ∀ x, f x = a ↔ x ∈ S)
    (hi : IsOpenEmbedding (fun x : ↥(Sᶜ) ↦ f x))
    {U : Set X} (hu : S ⊆ U) : f ⁻¹' (f '' U) = U := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro x ⟨y,hy,he⟩
  by_cases hx : x ∈ S
  · exact hu hx
  have hn : y ∉ S := fun h ↦ hx ((hs x).mp (he.symm.trans ((hs y).mpr h)))
  have hxy : (⟨y,hn⟩ : ↥(Sᶜ)) = ⟨x,hx⟩ := hi.injective he
  have eq : y = x := congrArg Subtype.val hxy
  exact eq ▸ hy

theorem isIso_relative_of_collapse [T1Space Y] {a : Y}
    (f : C(X,Y)) (hs : ∀ x, f x = a ↔ x ∈ S) (hq : IsQuotientMap f)
    (hi : IsOpenEmbedding (fun x : ↥(Sᶜ) ↦ f x))
    {B : Set Y} (ha : a ∈ B) (hb : ContractibleSpace B)
    {U : Set X} (ho : IsOpen U) (hu : S ⊆ U) (hm : MapsTo f U B)
    (e : ContinuousMap.HomotopyEquiv S U) (he : ∀ x, (e x : X) = x) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (subsetHom f
      (show MapsTo f S {a} from fun x ↦ (hs x).mpr)) R n) := by
  have hp := preimage_image_of_collapse f hs hi hu
  have hv : IsOpen (f '' U) := by
    rw [← hq.isCoinducing.isOpen_preimage,hp]
    exact ho
  have ht : {a} ⊆ f '' U := by
    obtain ⟨x,hx⟩ := hq.surjective a
    exact singleton_subset_iff.mpr ⟨x,hu ((hs x).mp hx),hx⟩
  have hS : IsOpen Sᶜ := by
    have h : S = f ⁻¹' {a} := Set.ext fun x ↦ (hs x).symm
    rw [h]
    exact (isClosed_singleton.preimage f.continuous).isOpen_compl
  have hr : (f '' U)ᶜ ⊆ f '' Sᶜ := by
    intro y hy
    obtain ⟨x,rfl⟩ := hq.surjective y
    exact ⟨x,fun hx ↦ hy ⟨x,hu hx,rfl⟩,rfl⟩
  exact isIso_subsetHom_of_enlargements R f _ hu ht hm.image_subset (mapsTo_image f U) n
    (isIso_enlarge R hu e he n) (isIso_enlarge_singleton R ha hb n)
    (isIso_excision_on_complement R f _ hp.le ho hv hS (compl_subset_compl.mpr hu) hi hr n)

end ComplexGeometry.Singular
