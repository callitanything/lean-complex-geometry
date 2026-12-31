module

public import ANNS.ChapterIII.IntrinsicFormDensity
public import ANNS.ChapterIII.DolbeaultChartRestriction
public import ANNS.ChapterIII.FormGluing
public import ANNS.ChapterIII.LocalBidegreeProduct
public import ANNS.ChapterIII.LineBundleClasses

/-!
# Scalar forms read in the frames of a bundle

The vendored library reads a product of forms in the charts and frames of the
bundle. Here such a scalar form is glued to a form with values in the trivial
line bundle.
-/

@[expose] public noncomputable section

open TopologicalSpace Set
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII
open HolBundle HolBundle.Presentation HolBundle.Presentation.Display
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped Topology Manifold ContDiff Bundle

namespace ComplexGeometry.ANNSComparison.ScalarForm

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) V)]
variable {P : Presentation A V r} {U : Opens X} {p q : ℕ}

variable (A) in
/-- The presentation of the trivial line bundle. -/
abbrev trivialLine := (Line.trivial A).data

/-- The same chart and domain, with the constant frame of the trivial line. -/
def display (a : P.Display) : (trivialLine A).Display where
  chart := a.chart
  admitted := a.admitted
  T := (trivialLine A).U ()
  frame := (trivialLine A).localFrame ()
  base := a.base
  source := a.source
  valid := fun _ _ ↦ mem_univ _

private theorem coefficient_display (a b : P.Display) (i j : Fin 1) (x : X) :
    (display a).coefficient (display b) i j x = 1 := by
  change ((trivialLine A).localFrame ()).read x (((trivialLine A).localFrame ()).write x _) i = 1
  rw [((trivialLine A).localFrame ()).read_write (mem_univ x),Subsingleton.elim i j,Pi.single_eq_same]

/-- In constant frames only the change of coordinates remains. -/
private theorem transform_display (a b : P.Display) (h : a.base ≤ b.base) (u : Local b.domain) :
    (display a).transform (display b) h (fun _ ↦ u) =
      fun _ ↦ pull (a.substitution b h) u := by
  apply (display a).ext
  intro x hx i
  rw [Display.at_transform _ _ _ _ _ hx,Fin.sum_univ_one,coefficient_display,one_smul]
  have h₁ := (a.substitution b h).pullForm_apply u (a.to_domain hx)
  rw [show a.coords b (a.e x) = b.e x by
    rw [Display.coords,Function.comp_apply,a.e.left_inv (a.source hx)]] at h₁
  exact h₁.symm

variable (α : P.BaseForm U) (hα : ∀ a, α.val a ∈ degree a.val.domain p q)

/-- The form on the domain of one display. -/
def piece (a : P.Inside U) : (trivialLine A).Form a.val.base p q :=
  (display a.val).assemble (fun _ ↦ α.val a) fun _ ↦ hα a

theorem piece_restrict (c a : P.Inside U) (h : c.val.base ≤ a.val.base) :
    (trivialLine A).restrictForm p q h (piece α hα a) = piece α hα c := by
  apply (display c.val).form_ext
  refine Eq.trans ?_ ((display c.val).assemble_column _ _).symm
  refine (transform_display c.val a.val h (α.val a)).trans ?_
  exact funext fun _ ↦ (α.change c.val a.val c.property a.property h).symm

theorem piece_agrees : Form.Agrees (fun a : P.Inside U ↦ a.val.base) (piece α hα) := by
  intro a b
  let c : P.Inside U := ⟨a.val.cut b.val.base,(a.val.cut_le _).trans a.property⟩
  exact (piece_restrict α hα c a inf_le_left).trans (piece_restrict α hα c b inf_le_right).symm

theorem le_iSup_base : U ≤ iSup fun a : P.Inside U ↦ a.val.base := fun _ hx ↦
  let ⟨a,ha⟩ := Hodge.inside P hx
  Opens.mem_iSup.mpr ⟨a,ha⟩

/-- A scalar form read in the displays of a bundle, as a form with values in the
trivial line bundle. -/
def toForm : (trivialLine A).Form U p q :=
  (trivialLine A).restrictForm p q (le_iSup_base (P := P)) (Form.glue _ _ (piece_agrees α hα)).choose

theorem toForm_restrict (a : P.Inside U) :
    (trivialLine A).restrictForm p q a.property (toForm α hα) = piece α hα a :=
  (Form.glue _ _ (piece_agrees α hα)).choose_spec.1 a

/-- In the constant frame its only component is the given form. -/
theorem toForm_val (a : P.Inside U) :
    (toForm α hα).val ⟨display a.val,a.property⟩ = fun _ ↦ α.val a := by
  have h := congrArg (fun f ↦ f.val ⟨display a.val,le_rfl⟩) (toForm_restrict α hα a)
  exact h.trans ((display a.val).assemble_column _ _)

/-- Forms in the trivial line agree if they agree in the constant frame over the
charts of a bundle. -/
theorem form_ext_display (P : Presentation A V r) {f g : (trivialLine A).Form U p q}
    (h : ∀ a : P.Inside U, f.val ⟨display a.val,a.property⟩ = g.val ⟨display a.val,a.property⟩) :
    f = g := by
  apply Form.point_ext
  intro a x hx hu i
  obtain ⟨c,hc⟩ := Hodge.inside P hu
  have hz : Form.point f (display c.val) x = Form.point g (display c.val) x := by
    funext t
    rw [Form.point_eq f (display c.val) c.property hc,Form.point_eq g (display c.val) c.property hc,h c]
  rw [Form.point_change f a (display c.val) hx hc hu i,
    Form.point_change g a (display c.val) hx hc hu i,hz]

end ComplexGeometry.ANNSComparison.ScalarForm
