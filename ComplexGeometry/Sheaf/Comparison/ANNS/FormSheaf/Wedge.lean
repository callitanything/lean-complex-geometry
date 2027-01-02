module

public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Action
import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.BaseFormIntegral
public import ANNS.ChapterI.NonnegativeCohomologyAdapter
public import ANNS.ChapterIII.SerreContraction
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.BaseForm

/-!
# Products of forms on an open set

For two bundles with a perfect pairing given by dual frames, the product of a form
of type `(0,i)` with values in the first and a form of type `(k,j)` with values in
the second is a scalar form of type `(k,i+j)`. The first form is on the left. The product is
bilinear over the holomorphic functions and satisfies the Leibniz rule.
-/

@[expose] public noncomputable section

open TopologicalSpace Set
open scoped ContDiff Manifold Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open ComplexGeometry.ANNSComparison.ScalarForm

namespace ComplexGeometry.ANNSComparison.FormSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V W : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) V)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) W)]
variable {P : Presentation A V r} {Q : Presentation A W r} {U T : Opens X} {i j k m p q : ℕ}

variable (B : Partners P Q)

theorem wedge_mem (v : P.Form U 0 i) (w : Q.Form U k j) (h : i + j = m) (a : Q.Inside U) :
    B.flip.localWedge v w a ∈ degree a.val.domain k m := by
  subst h
  have hd : degree a.val.domain (0 + k) (i + j) = degree a.val.domain k (i + j) := by
    rw [Nat.zero_add]
  rw [← hd]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  let c : Local a.val.domain := v.val (B.flip.inside a) t
  have hc : c ∈ degree a.val.domain 0 i := v.property.2 _ (B.flip.inside a).property t
  have hw := w.property.2 _ a.property t
  exact wedge_degree (U := a.val.domain) hc hw

/-- The product `v ∧ w`, contracted by the pairing, with `v` on the left. -/
def wedge (v : P.Form U 0 i) (w : Q.Form U k j) (h : i + j = m) : (trivialLine A).Form U k m :=
  toForm (B.flip.wedge v w) (wedge_mem B v w h)

theorem wedge_val (v : P.Form U 0 i) (w : Q.Form U k j) (h : i + j = m) (a : Q.Inside U) :
    (wedge B v w h).val ⟨display a.val,a.property⟩ = fun _ ↦ B.flip.localWedge v w a :=
  toForm_val _ _ a

/-- The product at a point, in a frame of `Q` and the dual frame of `P`. -/
theorem point_wedge (v : P.Form U 0 i) (w : Q.Form U k j) (h : i + j = m) (a : Q.Inside U)
    {x : X} (hx : x ∈ a.val.base) (t : Fin 1) :
    Form.point (wedge B v w h) (display a.val) x t =
      ∑ s, (show Bidegree.Alg a.val.dim from Form.point v (B.flip.display a.val) x s) *
        Form.point w a.val x s :=
  (point_toForm _ _ a hx t).trans (B.flip.localWedge_point v w a hx)

theorem wedge_add_left (v v' : P.Form U 0 i) (w : Q.Form U k j) (h : i + j = m) :
    wedge B (v + v') w h = wedge B v w h + wedge B v' w h := by
  refine form_ext_display Q fun a ↦ (wedge_val B _ w h a).trans ?_
  funext t
  have h₁ := congrFun (wedge_val B v w h a) t
  have h₂ := congrFun (wedge_val B v' w h a) t
  refine Eq.trans ?_ (congrArg₂ (· + ·) h₁ h₂).symm
  let c (z : P.Form U 0 i) (s : Fin r) : Local a.val.domain := z.val (B.flip.inside a) s
  change ∑ s, (c v s + c v' s) * w.val a s = (∑ s, c v s * w.val a s) + ∑ s, c v' s * w.val a s
  simp only [add_mul,Finset.sum_add_distrib]

theorem wedge_add_right (v : P.Form U 0 i) (w w' : Q.Form U k j) (h : i + j = m) :
    wedge B v (w + w') h = wedge B v w h + wedge B v w' h := by
  refine form_ext_display Q fun a ↦ (wedge_val B v _ h a).trans ?_
  funext t
  have h₁ := congrFun (wedge_val B v w h a) t
  have h₂ := congrFun (wedge_val B v w' h a) t
  refine Eq.trans ?_ (congrArg₂ (· + ·) h₁ h₂).symm
  let c (s : Fin r) : Local a.val.domain := v.val (B.flip.inside a) s
  change ∑ s, c s * (w.val a s + w'.val a s) = (∑ s, c s * w.val a s) + ∑ s, c s * w'.val a s
  simp only [mul_add,Finset.sum_add_distrib]

theorem wedge_smul_left (f : A.Ring U) (v : P.Form U 0 i) (w : Q.Form U k j) (h : i + j = m) :
    wedge B (f • v) w h = f • wedge B v w h := by
  refine form_ext_display Q fun a ↦ (wedge_val B _ w h a).trans ?_
  funext t
  let g : Local a.val.domain :=
    scalar a.val.domain ((smoothOn_extend (P := P) f).read (B.flip.inside a))
  let c (s : Fin r) : Local a.val.domain := v.val (B.flip.inside a) s
  refine Eq.trans ?_ (congrArg (g * ·) (congrFun (wedge_val B v w h a) t)).symm
  change ∑ s, (g * c s) * w.val a s = g * ∑ s, c s * w.val a s
  simp only [Finset.mul_sum,mul_assoc]

theorem wedge_smul_right (f : A.Ring U) (v : P.Form U 0 i) (w : Q.Form U k j) (h : i + j = m) :
    wedge B v (f • w) h = f • wedge B v w h := by
  refine form_ext_display Q fun a ↦ (wedge_val B v _ h a).trans ?_
  funext t
  let g : Local a.val.domain := scalar a.val.domain ((smoothOn_extend (P := Q) f).read a)
  let c (s : Fin r) : Local a.val.domain := v.val (B.flip.inside a) s
  refine Eq.trans ?_ (congrArg (g * ·) (congrFun (wedge_val B v w h a) t)).symm
  change ∑ s, c s * (g * w.val a s) = g * ∑ s, c s * w.val a s
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_assoc,← scalar_comm,mul_assoc]

theorem wedge_zero_left (w : Q.Form U k j) (h : i + j = m) :
    wedge B (0 : P.Form U 0 i) w h = 0 := by
  have hz := wedge_smul_left B 0 0 w h
  rwa [zero_smul,zero_smul] at hz

theorem wedge_zero_right (v : P.Form U 0 i) (h : i + j = m) :
    wedge B v (0 : Q.Form U k j) h = 0 := by
  have hz := wedge_smul_right B 0 v (0 : Q.Form U k j) h
  rwa [zero_smul,zero_smul] at hz

/-- Restriction of the product. -/
theorem restrict_wedge (l : T ≤ U) (v : P.Form U 0 i) (w : Q.Form U k j) (h : i + j = m) :
    (trivialLine A).restrictForm k m l (wedge B v w h) =
      wedge B (P.restrictForm 0 i l v) (Q.restrictForm k j l w) h :=
  form_ext_display Q fun a ↦
    (wedge_val B v w h ⟨a.val,a.property.trans l⟩).trans
      (wedge_val B (P.restrictForm 0 i l v) (Q.restrictForm k j l w) h a).symm

/-- The Leibniz rule. The sign is that of the degree of `v`. -/
theorem dbar_wedge (v : P.Form U 0 i) (w : Q.Form U k j) (h : i + j = m) :
    (trivialLine A).dbar U k m (wedge B v w h) =
      wedge B (P.dbar U 0 i v) w (show i + 1 + j = m + 1 by omega) +
        (-1 : ℂ) ^ i • wedge B v (Q.dbar U k j w) (show i + (j + 1) = m + 1 by omega) := by
  refine form_ext_display Q fun a ↦ ?_
  funext t
  have h₀ := congrFun (wedge_val B v w h a) t
  have h₁ := congrFun (wedge_val B (P.dbar U 0 i v) w (show i + 1 + j = m + 1 by omega) a) t
  have h₂ := congrFun (wedge_val B v (Q.dbar U k j w) (show i + (j + 1) = m + 1 by omega) a) t
  refine (congrArg (onForms a.val.domain .anti) h₀).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun x y ↦ x + (-1 : ℂ) ^ i • y) h₁ h₂).symm
  have hl := B.flip.wedge_dbar v w a
  rw [Nat.zero_add] at hl
  exact hl

/-- With a closed form on the right the product commutes with `∂̄`. -/
theorem dbar_wedge_of_closed_right (v : P.Form U 0 i) (w : Q.Form U k j) (hw : Q.dbar U k j w = 0)
    (h : i + j = m) : (trivialLine A).dbar U k m (wedge B v w h) =
      wedge B (P.dbar U 0 i v) w (show i + 1 + j = m + 1 by omega) := by
  rw [dbar_wedge,hw,wedge_zero_right,smul_zero,add_zero]

/-- With a holomorphic section on the left the product commutes with `∂̄`. -/
theorem dbar_wedge_of_closed_left (v : P.Form U 0 0) (w : Q.Form U k j) (hv : P.dbar U 0 0 v = 0) :
    (trivialLine A).dbar U k j (wedge B v w (Nat.zero_add j)) =
      wedge B v (Q.dbar U k j w) (Nat.zero_add (j + 1)) := by
  rw [dbar_wedge,hv,wedge_zero_left,pow_zero,one_smul,zero_add]

/-- The product of closed forms is closed. -/
theorem dbar_wedge_eq_zero (v : P.Form U 0 i) (w : Q.Form U k j) (hv : P.dbar U 0 i v = 0)
    (hw : Q.dbar U k j w = 0) (h : i + j = m) :
    (trivialLine A).dbar U k m (wedge B v w h) = 0 := by
  rw [dbar_wedge_of_closed_right B v w hw,hv,wedge_zero_left]

/-- The product of closed forms on the whole space, with `v` on the left. -/
def wedgeCycle {l : ℕ} (v : ANNS.NonnegativeCohomology.cycles (P.dbar ⊤ 0) q)
    (w : ANNS.NonnegativeCohomology.cycles (Q.dbar ⊤ k) l) (h : q + l = m) :
    ANNS.NonnegativeCohomology.cycles ((trivialLine A).dbar ⊤ k) m :=
  ⟨wedge B v.val w.val h,dbar_wedge_eq_zero B v.val w.val v.property w.property h⟩

end ComplexGeometry.ANNSComparison.FormSheaf
