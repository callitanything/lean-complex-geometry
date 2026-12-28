module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.AddCommGrpCat
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Separation.Hausdorff

/-!
# Direct images of epimorphisms under closed maps with finite fibres

Choose local lifts in disjoint neighbourhoods of the points in the
fibre. Closedness gives a neighbourhood downstairs whose inverse
image is contained in their union. The fibre can be empty.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ComplexGeometry

variable {X Y : TopCat.{0}} (p : X ⟶ Y)

open scoped AlgebraicGeometry

variable {F G : TopCat.Sheaf AddCommGrpCat.{0} X}

private theorem sections_eq_of_bot (H : TopCat.Sheaf AddCommGrpCat.{0} X)
    (s t : H.obj.obj (op (⊥ : Opens X))) : s = t := by
  apply H.eq_of_locally_eq' (U := fun i : Empty ↦ nomatch i) ⊥ (fun i ↦ nomatch i)
  · simp
  · intro i
    exact nomatch i

private theorem sections_eq_of_empty (H : TopCat.Sheaf AddCommGrpCat.{0} X)
    (V : Opens X) (h : V = ⊥) (s t : H.obj.obj (op V)) : s = t := by
  subst V
  exact sections_eq_of_bot H s t

/-- A surjection of abelian sheaves remains surjective under this direct image. -/
theorem epi_pushforward_of_finite_fibres [T2Space X] (hc : IsClosedMap p)
    (hf : ∀ y, Set.Finite (p ⁻¹' {y})) (f : F ⟶ G) [Epi f] :
    Epi ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} p).map f) := by
  classical
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro O t y hy
  let P : Opens X := (Opens.map p).obj O
  let t' : G.obj.obj (op P) := t
  have hlocal := (TopCat.Presheaf.isLocallySurjective_iff f.hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr inferInstance)
  obtain ⟨N, hN, hdis⟩ := (hf y).t2_separation
  let I := ↥(p ⁻¹' {y})
  have hchoose (i : I) : ∃ (W : Opens X) (hW : W ≤ P) (v : F.obj.obj (op W)),
      f.hom.app (op W) v = G.obj.map (homOfLE hW).op t' ∧ i.val ∈ W := by
    have hi : i.val ∈ P := by
      change p i.val ∈ O
      rw [i.property]
      exact hy
    obtain ⟨W, hW, ⟨v, hv⟩, hm⟩ := hlocal P t' i.val hi
    exact ⟨W, hW, v, hv, hm⟩
  choose W hW v hv hmem using hchoose
  let V : I → Opens X := fun i ↦ W i ⊓ ⟨N i.val, (hN i.val).2⟩
  let T : Opens X := iSup V
  have hTi : ∀ i : I, i.val ∈ T := by
    intro i
    exact (le_iSup V i) ⟨hmem i, (hN i.val).1⟩
  have hTP : T ≤ P := iSup_le fun i ↦ le_trans inf_le_left (hW i)
  have hpair : ∀ i j : I, i ≠ j → V i ⊓ V j = ⊥ := by
    intro i j hij
    apply le_antisymm _ bot_le
    intro z hz
    have hd := hdis i.property j.property (fun h ↦ hij (Subtype.ext h))
    exact (Set.disjoint_left.mp hd hz.1.2 hz.2.2).elim
  let v' : ∀ i, F.obj.obj (op (V i)) := fun i ↦ F.obj.map (homOfLE inf_le_left).op (v i)
  have hcompat : TopCat.Presheaf.IsCompatible F.obj V v' := by
    intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · have hbot := hpair i j hij
      exact sections_eq_of_empty F _ hbot _ _
  obtain ⟨u, hu, _⟩ := F.existsUnique_gluing V v' hcompat
  let O' : Opens Y := O ⊓ ⟨(p '' (T : Set X)ᶜ)ᶜ, (hc _ T.isOpen.isClosed_compl).isOpen_compl⟩
  have hy' : y ∈ O' := by
    refine ⟨hy, ?_⟩
    rintro ⟨x, hx, hxy⟩
    exact hx (hTi ⟨x, hxy⟩)
  have hQ : (Opens.map p).obj O' ≤ T := by
    intro x hx
    by_contra hn
    exact hx.2 ⟨x, hn, rfl⟩
  refine ⟨O', inf_le_left, ⟨F.obj.map (homOfLE hQ).op u, ?_⟩, hy'⟩
  have hv' (i : I) : f.hom.app (op (V i)) (v' i) =
      G.obj.map (homOfLE (le_trans inf_le_left (hW i))).op t' := by
    change f.hom.app (op (V i)) (TopCat.Presheaf.restrictOpen (v i) (V i) inf_le_left) =
      TopCat.Presheaf.restrictOpen t' (V i) (le_trans inf_le_left (hW i))
    rw [TopCat.Presheaf.map_restrict f.hom inf_le_left, hv i]
    exact TopCat.Presheaf.restrict_restrict inf_le_left (hW i) t'
  have hu' := TopCat.Sheaf.eq_app_of_locally_eq hu (fun i ↦ le_trans inf_le_left (hW i)) hv'
  change f.hom.app (op ((Opens.map p).obj O')) (u |_ ((Opens.map p).obj O')) =
    TopCat.Presheaf.restrictOpen t' ((Opens.map p).obj O') (le_trans hQ hTP)
  rw [TopCat.Presheaf.map_restrict f.hom hQ, hu']
  exact TopCat.Presheaf.restrict_restrict hQ hTP t'

end ComplexGeometry
