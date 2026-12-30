module

public import ComplexGeometry.Analysis.Dolbeault.LocalForms
public import ANNS.ChapterIII.FormGluing

/-! # Gluing local coordinate descriptions of forms -/

@[expose] public noncomputable section
open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open HolBundle.Presentation.FormTopology
open scoped ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.DolCoordinates
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {p q : ℕ}

theorem point_eq_of_eval_eq {U T : Opens X} (a b : P.Display) (x : X)
    (ha : x ∈ a.base) (hb : x ∈ b.base) (hu : x ∈ U) (ht : x ∈ T)
    (v : P.Form U p q) (w : P.Form T p q) (he : eval b x v = eval b x w)
    (i : Fin r) : Form.point v a x i = Form.point w a x i := by
  have h := eval_change_of_eq a b x ha hb hu ht v w he
  have hv := congrArg (fun c ↦ vector c i) h
  simpa only [eval_expand a x ha hu v, eval_expand a x ha ht w] using hv

variable {ι : Type} (d : ι → P.Display)
  (s : ∀ i, X → Slot (d i).dim r p q → ℂ)
  (hs : ∀ i, ContDiffOn ℝ ∞ (fun z : H (d i).dim ↦ s i ((d i).e.symm z))
    ((d i).domain : Set (H (d i).dim)))

def localFamily (i : ι) : P.Form (d i).base p q :=
  localForm (d i) (fun z ↦ s i ((d i).e.symm z)) (hs i)

theorem eval_localFamily (i : ι) (x : X) (hx : x ∈ (d i).base) :
    eval (d i) x (localFamily d s hs i) = s i x := by
  rw [localFamily, eval_localForm (d i) _ _ x hx, (d i).e.left_inv ((d i).source hx)]

variable (compat : ∀ i j (x : X), x ∈ (d i).base → x ∈ (d j).base →
  transition (d i) (d j) x p q (s j x) = s i x)

include compat in
theorem localFamily_agrees : Form.Agrees (fun i ↦ (d i).base) (localFamily d s hs) := by
  intro i j
  apply Form.point_ext
  intro a x ha hx l
  rw [Form.point_restrict _ _ _ ha hx, Form.point_restrict _ _ _ ha hx]
  apply point_eq_of_eval_eq a (d i) x ha hx.1 hx.1 hx.2
  rw [eval_localFamily d s hs i x hx.1]
  rw [← transition_apply (d i) (d j) x hx.1 hx.2 hx.2 (localFamily d s hs j)]
  rw [eval_localFamily d s hs j x hx.2, compat i j x hx.1 hx.2]


include hs compat in
/-- Compatible smooth local coordinates glue uniquely to a global form. -/
theorem existsUnique_global (cover : ∀ x : X, ∃ i, x ∈ (d i).base) :
    ∃! v : P.Form ⊤ p q, ∀ i x, x ∈ (d i).base → eval (d i) x v = s i x := by
  have htop : (⨆ i, (d i).base) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := cover x
    exact Opens.mem_iSup.mpr ⟨i,hi⟩
  obtain ⟨v,hv,_⟩ := Form.glue (fun i ↦ (d i).base) (localFamily d s hs)
    (localFamily_agrees d s hs compat)
  let G : P.Form ⊤ p q := P.restrictForm p q htop.ge v
  have hG : ∀ i x, x ∈ (d i).base → eval (d i) x G = s i x := by
    intro i x hx
    rw [show eval (d i) x G = eval (d i) x v from eval_restrict (d i) x hx trivial htop.ge v]
    rw [← eval_restrict (d i) x hx hx (le_iSup (fun i ↦ (d i).base) i) v,
      hv i, eval_localFamily d s hs i x hx]
  refine ⟨G,hG,?_⟩
  intro w hw
  apply Form.point_ext
  intro a x ha _ l
  obtain ⟨i,hi⟩ := cover x
  apply point_eq_of_eval_eq a (d i) x ha hi trivial trivial
  rw [hw i x hi, hG i x hi]

end ComplexGeometry.DolCoordinates
