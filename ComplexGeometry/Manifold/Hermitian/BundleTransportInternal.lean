module

public import ANNS.ChapterIII.CompactDolbeaultHodge
public import ANNS.ChapterIII.TypedNakano
public import ANNS.ChapterIII.BundleGlobalFrame

/-!
# Transport of bundle-valued forms along an isomorphism of bundles

The operators on bundle-valued forms are given in a display by the chart, the metric matrix in the
frame and the components of the form. An isomorphism of bundles sends a display to one with the same
chart and the image frame. It therefore commutes with these operators.

This module is internal.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.BundleTransport
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.ComplexTangent TopologicalSpace
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ} {V W : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] [TopologicalSpace (Bundle.TotalSpace (H r) W)]
  {P : Presentation A V r} {Q : Presentation A W r}

/-- The display with the same chart and the image frame. -/
def sendDisplay (d : P.Iso Q) (a : P.Display) : Q.Display :=
  { chart := a.chart, admitted := a.admitted, T := a.T, frame := P.sendFrame Q d a.frame rfl
    base := a.base, source := a.source, valid := a.valid }

private theorem sendFrame_read (d : P.Iso Q) {T : Opens X} (e : P.Frame T) (x : X) (w : W x) :
    (P.sendFrame Q d e rfl).read x w = e.read x ((d.val x).symm w) := by
  by_cases hx : x ∈ T
  · simp only [Frame.read, dite_eq_left hx]
    rfl
  · simp only [Frame.read, dite_eq_right hx]
    rfl

theorem sendFrame_write (d : P.Iso Q) {T : Opens X} (e : P.Frame T) (x : X) (w : H r) :
    (P.sendFrame Q d e rfl).write x w = d.val x (e.write x w) := by
  by_cases hx : x ∈ T
  · simp only [Frame.write, dite_eq_left hx]
    rfl
  · simp only [Frame.write, dite_eq_right hx]
    exact (map_zero (d.val x)).symm

private theorem sendDisplay_coefficient (d : P.Iso Q) (a b : P.Display) :
    (sendDisplay d a).coefficient (sendDisplay d b) = a.coefficient b := by
  funext i j x
  change (P.sendFrame Q d a.frame rfl).read x ((P.sendFrame Q d b.frame rfl).write x _) i = _
  rw [sendFrame_read, sendFrame_write, LinearEquiv.symm_apply_apply]
  rfl

private theorem sendDisplay_transform (d : P.Iso Q) (a b : P.Display) (h : a.base ≤ b.base) :
    (sendDisplay d a).transform (sendDisplay d b) h = a.transform b h := by
  have he : (sendDisplay d a).entries (sendDisplay d b) h = a.entries b h := by
    funext i j
    refine scalar_ext fun z hz ↦ ?_
    refine ((sendDisplay d a).entries_eq (sendDisplay d b) h i j hz).eq_of_nhds.trans ?_
    refine Eq.trans ?_ (a.entries_eq b h i j hz).eq_of_nhds.symm
    exact congrFun (congrFun (congrFun (sendDisplay_coefficient d a b) i) j) _
  exact congrArg (WithFrame.act (a.substitution b h)) he

/-- Forms with values in `Q` as forms with values in `P`. -/
def pull (d : P.Iso Q) : Q.MixedForm ⊤ →ₗ[ℂ] P.MixedForm ⊤ where
  toFun v := ⟨fun a ↦ v.val ⟨sendDisplay d a.val, le_top⟩, fun a b _ _ h ↦ by
    rw [← sendDisplay_transform d a b h]
    exact v.property (sendDisplay d a) (sendDisplay d b) le_top le_top h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {n : ℕ} {b : A.Pure n} (g : Fundamental.Metric b)

private theorem pull_anti (d : P.Iso Q) (v : Q.MixedForm ⊤) :
    pull d (Hodge.anti Q ⊤ v) = Hodge.anti P ⊤ (pull d v) := rfl

private theorem sendDisplay_basisVector (d : P.Iso Q) (a : P.Display) (x : X) (i : Fin r) :
    (sendDisplay d a).basisVector x i = d.val x (a.basisVector x i) :=
  sendFrame_write d a.frame x _

/-- Pull a metric back along an isomorphism of bundles. -/
def pullMetric (d : P.Iso Q) (h : Q.Metric) : P.Metric where
  form x := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun u v ↦ h.form x (d.val x u) (d.val x v))
    (fun _ _ _ ↦ by rw [map_add, map_add]; rfl) (fun _ _ _ ↦ by rw [map_smul, map_smul]; rfl)
    (fun _ _ _ ↦ by rw [map_add, map_add]) (fun _ _ _ ↦ by rw [map_smul, map_smulₛₗ])
  symm x u v := h.symm x _ _
  pos x u hu := h.pos x _ ((map_ne_zero_iff _ (d.val x).injective).mpr hu)
  smooth a i j := by
    exact (h.smooth (sendDisplay d a) i j).congr fun z _ ↦ (congrArg₂ (fun u v ↦ h.form (a.e.symm z) u v) (sendDisplay_basisVector d a _ i)
      (sendDisplay_basisVector d a _ j)).symm

private theorem pullMetric_M (d : P.Iso Q) (h : Q.Metric) (a : P.Display) :
    (pullMetric d h).M a = h.M (sendDisplay d a) := by
  refine Matrix.ext fun i j ↦ scalar_ext fun z hz ↦ ?_
  refine ((pullMetric d h).gram_apply a ⟨z, hz⟩ j i).trans
    (Eq.trans ?_ (h.gram_apply (sendDisplay d a) ⟨z, hz⟩ j i).symm)
  exact (congrArg₂ (fun u v ↦ h.form (a.e.symm z) u v) (sendDisplay_basisVector d a _ j)
    (sendDisplay_basisVector d a _ i)).symm

private theorem pull_hol (d : P.Iso Q) (h : Q.Metric) (v : Q.MixedForm ⊤) :
    pull d (Hodge.hol h ⊤ v) = Hodge.hol (pullMetric d h) ⊤ (pull d v) := by
  refine Subtype.ext (funext fun a ↦ ?_)
  change holOp (chern (h.M (sendDisplay d a.val))) _ = holOp (chern ((pullMetric d h).M a.val)) _
  rw [pullMetric_M]
  rfl

private theorem pull_antiDag (d : P.Iso Q) (h : Q.Metric) (v : Q.MixedForm ⊤) :
    pull d (Hodge.antiDag g h ⊤ v) = Hodge.antiDag g (pullMetric d h) ⊤ (pull d v) :=
  congrArg (Hodge.starE g P ⊤) (pull_hol d h (Hodge.starE g Q ⊤ v))

private theorem pull_box (d : P.Iso Q) (h : Q.Metric) (v : Q.MixedForm ⊤) :
    pull d (Hodge.box g h ⊤ v) = Hodge.box g (pullMetric d h) ⊤ (pull d v) := by
  change pull d (Hodge.anti Q ⊤ (Hodge.antiDag g h ⊤ v) + Hodge.antiDag g h ⊤ (Hodge.anti Q ⊤ v)) = _
  rw [map_add, pull_anti, pull_antiDag, pull_antiDag, pull_anti]
  rfl

/-- The inverse isomorphism. -/
def reverse (d : P.Iso Q) : Q.Iso P := ⟨fun x ↦ (d.val x).symm, P.inverse Q d.val d.property⟩

private theorem sendDisplay_reverse (d : P.Iso Q) (a : Q.Display) :
    sendDisplay d (sendDisplay (reverse d) a) = a := by
  have h : P.sendFrame Q d (Q.sendFrame P (reverse d) a.frame rfl) rfl = a.frame := by
    have hb : (P.sendFrame Q d (Q.sendFrame P (reverse d) a.frame rfl) rfl).basis = a.frame.basis := by
      funext y
      refine Module.Basis.eq_of_apply_eq fun i ↦ ?_
      exact (d.val y.val).apply_symm_apply _
    cases hf : a.frame with
    | mk basis sections =>
      rw [hf] at hb
      cases hg : P.sendFrame Q d (Q.sendFrame P (reverse d) ⟨basis, sections⟩ rfl) rfl with
      | mk basis' sections' =>
        rw [hg] at hb
        cases hb
        rfl
  cases a
  simp only [sendDisplay] at h ⊢
  rw [h]

private theorem pull_reverse (d : P.Iso Q) (v : Q.MixedForm ⊤) : pull (reverse d) (pull d v) = v := by
  refine Subtype.ext (funext fun a ↦ ?_)
  have h : (⟨sendDisplay d (sendDisplay (reverse d) a.val), le_top⟩ : Q.Inside ⊤) = a :=
    Subtype.ext (sendDisplay_reverse d a.val)
  exact eq_of_heq (congr_arg_heq v.val h)

/-- Forms of type `(p, q)` with values in isomorphic bundles. -/
def pullForm (d : P.Iso Q) (p q : ℕ) : Q.Form ⊤ p q ≃ₗ[ℂ] P.Form ⊤ p q where
  toFun v := ⟨(pull d (Q.asMixed ⊤ p q v)).val, (pull d (Q.asMixed ⊤ p q v)).property,
    fun a _ i ↦ v.property.2 (sendDisplay d a) le_top i⟩
  invFun v := ⟨(pull (reverse d) (P.asMixed ⊤ p q v)).val, (pull (reverse d) (P.asMixed ⊤ p q v)).property,
    fun a _ i ↦ v.property.2 (sendDisplay (reverse d) a) le_top i⟩
  left_inv v := by
    exact Subtype.ext (congrArg (fun w : Q.MixedForm ⊤ ↦ w.val) (pull_reverse d (Q.asMixed ⊤ p q v)))
  right_inv v := by
    exact Subtype.ext (congrArg (fun w : P.MixedForm ⊤ ↦ w.val)
      (pull_reverse (reverse d) (P.asMixed ⊤ p q v)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullForm_laplace (d : P.Iso Q) (h : Q.Metric) {p q : ℕ} (v : Q.Form ⊤ p q) :
    pullForm d p q (Hodge.laplace g h ⊤ p q v) =
      Hodge.laplace g (pullMetric d h) ⊤ p q (pullForm d p q v) :=
  Subtype.ext (congrArg (fun w : P.MixedForm ⊤ ↦ w.val) (pull_box g d h (Q.asMixed ⊤ p q v)))

theorem pullForm_point (d : P.Iso Q) {p q : ℕ} (v : Q.Form ⊤ p q) (a : P.Display) {x : X}
    (hx : x ∈ a.base) (i : Fin r) :
    Form.point (pullForm d p q v) a x i = Form.point v (sendDisplay d a) x i :=
  (Form.point_eq _ a le_top hx i).trans (Form.point_eq v (sendDisplay d a) le_top hx i).symm

end ComplexGeometry.BundleTransport
