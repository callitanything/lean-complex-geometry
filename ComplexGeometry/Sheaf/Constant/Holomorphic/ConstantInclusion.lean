module

public import ANNS.ChapterII.CompactTraceSections
public import ANNS.ChapterII.CechBaseConstant
public import ANNS.ChapterII.CechBaseDerived

/-!
# Inverse image of locally constant functions on a subspace
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : TopCat.{0}} (Z : Set X) (P : Type) [AddCommGroup P]

open TopCat.Presheaf

private def constantSection (Y : TopCat.{0}) (P : Type) [AddCommGroup P]
    (U : Opens Y) (a : P) : S (GX Y P).obj U :=
  ⟨fun _ ↦ a, IsLocallyConstant.const a⟩

private noncomputable def constantGerm (Y : TopCat.{0}) (P : Type) [AddCommGroup P] (y : Y) (a : P) :
    ↥(stalk (GX Y P).obj y) :=
  germ (GX Y P).obj ⊤ y trivial (constantSection Y P ⊤ a)

private theorem constantGerm_bijective (Y : TopCat.{0}) (P : Type) [AddCommGroup P] (y : Y) :
    Function.Bijective (constantGerm Y P y) := by
  constructor
  · intro a b hab
    obtain ⟨W, hy, i, j, he⟩ := germ_eq (GX Y P).obj y (show y ∈ (⊤ : Opens Y) from trivial)
      (show y ∈ (⊤ : Opens Y) from trivial) _ _ hab
    exact congrArg (fun t : S (GX Y P).obj W ↦ t.val ⟨y, hy⟩) he
  · intro z
    obtain ⟨U, hy, s, rfl⟩ := exists_germ_eq (GX Y P).obj z
    obtain ⟨A, hA, hAo, hyA⟩ := mem_nhds_iff.mp (s.property.eventually_eq ⟨y, hy⟩)
    let W : Opens Y := ⟨Subtype.val '' A, U.isOpen.isOpenMap_subtypeVal _ hAo⟩
    have hWU : W ≤ U := by rintro x ⟨v, hv, rfl⟩; exact v.property
    have hyW : y ∈ W := ⟨⟨y, hy⟩, hyA, rfl⟩
    refine ⟨s.val ⟨y, hy⟩, ?_⟩
    symm
    apply germ_ext (GX Y P).obj W hyW (homOfLE hWU) (homOfLE le_top)
    apply Subtype.ext
    funext w
    obtain ⟨v, hv, he⟩ := w.property
    change s.val ⟨w.val, hWU w.property⟩ = s.val ⟨y, hy⟩
    have hv' := hA hv
    change s.val v = s.val ⟨y, hy⟩ at hv'
    simpa only [← he] using hv'

theorem isIso_adjoint_constant_inclusion :
    IsIso (BaseMap.adjoint (Trace.incl Z) (BaseMap.constant (Trace.incl Z) P)) := by
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro z
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let a := BaseMap.adjoint (Trace.incl Z) (BaseMap.constant (Trace.incl Z) P)
  let m := (stalkFunctor AddCommGrpCat (X := TopCat.of Z) z).map a.hom
  have hm (p : P) : m ((Trace.onStalk Z (GX X P) z).hom (constantGerm X P z.val p)) =
      constantGerm (TopCat.of Z) P z p := by
    dsimp only [constantGerm, m, a]
    rw [Trace.onStalk_germ, stalkFunctor_map_germ_apply]
    have hsec (s : S (GX X P).obj ⊤) :
        BaseMap.sec (Trace.incl Z) (BaseMap.unit (Trace.incl Z) (GX X P)) ⊤ s =
          Trace.onSec Z (GX X P) ⊤ s := by
      unfold Trace.onSec
      rw [Trace.unit_eq]
      rfl
    have hcomp := BaseMap.sec_unit (Trace.incl Z) (BaseMap.constant (Trace.incl Z) P)
      ⊤ (constantSection X P ⊤ p)
    rw [hsec] at hcomp
    rw [← hcomp]
    have hg := germ_res_apply (GX (TopCat.of Z) P).obj
      (homOfLE (show Trace.tr Z ⊤ ≤ ⊤ from le_top)) z
      (show z ∈ Trace.tr Z ⊤ from trivial) (constantSection (TopCat.of Z) P ⊤ p)
    exact hg.symm

  constructor
  · intro s t hst
    obtain ⟨s', rfl⟩ := ((ConcreteCategory.isIso_iff_bijective
      (Trace.onStalk Z (GX X P) z).hom).mp inferInstance).2 s
    obtain ⟨t', rfl⟩ := ((ConcreteCategory.isIso_iff_bijective
      (Trace.onStalk Z (GX X P) z).hom).mp inferInstance).2 t
    obtain ⟨p, rfl⟩ := (constantGerm_bijective X P z.val).2 s'
    obtain ⟨q, rfl⟩ := (constantGerm_bijective X P z.val).2 t'
    have hpq : p = q := (constantGerm_bijective (TopCat.of Z) P z).1 (by
      simpa only [← hm] using hst)
    subst q
    rfl
  · intro s
    obtain ⟨p, rfl⟩ := (constantGerm_bijective (TopCat.of Z) P z).2 s
    exact ⟨(Trace.onStalk Z (GX X P) z).hom (constantGerm X P z.val p), hm p⟩

end DirectImage

end ComplexGeometry
