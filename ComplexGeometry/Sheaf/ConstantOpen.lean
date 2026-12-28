module

public import ANNS.ChapterII.CechBaseConstant
public import ANNS.ChapterII.CechBaseDerived
public import ANNS.ChapterII.CompactOpenComparison

/-!
# Restriction of a locally constant sheaf to an open subspace
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison

variable {X : TopCat.{0}} (D : Opens X)
  (P : Type) [AddCommGroup P]

theorem bijective_constant_open {V : Opens X} (h : V ≤ D) :
    Function.Bijective (BaseMap.sec (Trace.incl (D : Set X))
      (BaseMap.constant (Trace.incl (D : Set X)) P) V) := by
  let e : ↥(BaseMap.pre (Trace.incl (D : Set X)) V) ≃ₜ V := {
    toFun := BaseMap.onOpen (Trace.incl (D : Set X)) V
    invFun := fun x ↦ ⟨⟨x.val, h x.property⟩, x.property⟩
    left_inv := by intro x; cases x with | mk x hx => cases x; rfl
    right_inv := by intro x; cases x; rfl
    continuous_toFun := (BaseMap.onOpen (Trace.incl (D : Set X)) V).continuous
    continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  constructor
  · intro s t he
    apply Subtype.ext
    funext x
    have hh := congrArg (fun q ↦ q.val (e.symm x)) he
    exact hh
  · intro t
    refine ⟨⟨t.val ∘ e.symm, t.property.comp_continuous e.symm.continuous⟩, ?_⟩
    apply Subtype.ext
    funext x
    exact congrArg t.val (e.symm_apply_apply x)

theorem isIso_adjoint_constant_open :
    IsIso (BaseMap.adjoint (Trace.incl (D : Set X))
      (BaseMap.constant (Trace.incl (D : Set X)) P)) := by
  apply (ObjectProperty.isIso_hom_iff _).mp
  rw [NatTrans.isIso_iff_isIso_app]
  intro W
  obtain ⟨V, hV, he⟩ := Trace.extend (Z := (D : Set X)) (B := D)
    (U := unop W) (le_top.trans (Trace.top_le_tr (Set.Subset.refl (D : Set X))))
  have h₁ := bijective_constant_open D P hV
  have h₂ := FrechetCech.bijective_onSec (TopologicalComparison.GX X P) (Z := (D : Set X))
    (D := V) hV
  have hsec (s : S (TopologicalComparison.GX X P).obj V) :
      BaseMap.sec (Trace.incl (D : Set X))
        (BaseMap.unit (Trace.incl (D : Set X)) (TopologicalComparison.GX X P)) V s =
      Trace.onSec (D : Set X) (TopologicalComparison.GX X P) V s := by
    unfold Trace.onSec
    rw [Trace.unit_eq]
    rfl
  have hcomp (s : S (TopologicalComparison.GX X P).obj V) :
      (BaseMap.adjoint (Trace.incl (D : Set X))
        (BaseMap.constant (Trace.incl (D : Set X)) P)).hom.app (op (Trace.tr (D : Set X) V))
        (Trace.onSec (D : Set X) (TopologicalComparison.GX X P) V s) =
      BaseMap.sec (Trace.incl (D : Set X)) (BaseMap.constant (Trace.incl (D : Set X)) P) V s := by
    have hh := BaseMap.sec_unit (Trace.incl (D : Set X))
      (BaseMap.constant (Trace.incl (D : Set X)) P) V s
    rw [hsec] at hh
    exact hh.symm
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective ((BaseMap.adjoint (Trace.incl (D : Set X))
    (BaseMap.constant (Trace.incl (D : Set X)) P)).hom.app (op (unop W)))
  rw [← he]
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := h₂.2 x
    obtain ⟨y, rfl⟩ := h₂.2 y
    apply congrArg (Trace.onSec (D : Set X) (TopologicalComparison.GX X P) V)
    apply h₁.1
    simpa only [hcomp] using hxy
  · intro y
    obtain ⟨x, hx⟩ := h₁.2 y
    exact ⟨Trace.onSec (D : Set X) (TopologicalComparison.GX X P) V x, (hcomp x).trans hx⟩

end DirectImage

end ComplexGeometry
