module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FormDolbeault
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.ScalarForms
public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Wedge
public import ANNS.ChapterIII.SerreSheafCoefficients

/-!
# Evaluation as contraction of holomorphic forms

Let `s` be a section of a bundle, `t` a section of its dual and `κ` a holomorphic
form. The contraction of `s` with `κ ⊗ t`, as forms with values in the bundle and
its dual, is the scalar form `⟨t,s⟩ κ`. No sign occurs, since `s` has degree zero.
-/

@[expose] public noncomputable section

open TopologicalSpace CategoryTheory Opposite Set
open scoped ContDiff Manifold Bundle TensorProduct
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open HolBundle HolBundle.Presentation RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ComplexGeometry.ANNSComparison.ScalarForm

namespace ComplexGeometry.ANNSComparison.FormSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n r : ℕ}

/-- Coordinates in a frame of the dual and in the dual frame compute the evaluation. -/
theorem sum_dual_read {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) V)] (P : Presentation A V r)
    (a : (Dual.bundle P).data.Display) {x : X} (hx : x ∈ a.base) (v : V x)
    (φ : Module.Dual ℂ (V x)) :
    ∑ s, ((Partners.evaluation P).flip.display a).frame.read x v s * a.frame.read x φ s = φ v := by
  let w (s : Fin r) : Module.Dual ℂ (V x) := a.frame.write x (Pi.single s 1)
  have h₁ (s : Fin r) : ((Partners.evaluation P).flip.display a).frame.read x v s = w s v :=
    (Partners.evaluation P).flip.frame_read a.frame (a.valid hx) v s
  let L : (Fin r → ℂ) →ₗ[ℂ] ℂ := (LinearMap.applyₗ v).comp (a.frame.write x)
  have h₂ : L (a.frame.read x φ) = φ v :=
    congrArg (fun f : Module.Dual ℂ (V x) ↦ f v) (a.frame.write_read (a.valid hx) φ)
  rw [← h₂,L.pi_apply_eq_sum_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h₃ : (fun j ↦ if s = j then (1 : ℂ) else 0) = Pi.single s 1 := by
    funext j
    simp only [Pi.single_apply,eq_comm]
  rw [h₁ s,h₃,smul_eq_mul,mul_comm]
  rfl

variable (h : A.Pure n) {U : Opens X}

/-- The value of a holomorphic scalar form in the constant frame. -/
theorem point_omegaTrivial {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) V)] {P : Presentation A V r}
    (p : ℕ) (κ : sec (Tangent.omega h p) U) (a : P.Display)
    {x : X} (hx : x ∈ a.base) (hu : x ∈ U) (i : Fin 1) :
    Form.point ((Tangent.omegaEncoding h p (Line.trivial A)).toForm U
      ((Tangent.valued h p (Line.trivial A)).data.fromSheaf U
        ((Tangent.omegaTrivial h p).inv.val.app (op U) κ))) (display a) x i =
          Tangent.readAt h p a.chart x ((Tangent.forms h p).data.predicate.ev κ ⟨x,hu⟩) := by
  let y : U := ⟨x,hu⟩
  refine ((Tangent.omegaEncoding h p (Line.trivial A)).toForm_apply _
    (display a) hx hu i).trans ?_
  have hv := omegaTrivial_inv_value h p κ y
  refine (congrArg (fun z ↦ Tangent.readAt h p a.chart x ((display a).extract x i z)) hv).trans ?_
  refine (congrArg (Tangent.readAt h p a.chart x) ((display a).extract_pure i _ _)).trans ?_
  have h₁ : (display a).frame.read x ((Line.trivial A).data.predicate.ev (lineUnit A U) y) i = 1 := by
    refine (congrFun ((trivialLine A).read_localFrame (i := ()) (mem_univ x) _) i).trans ?_
    refine Eq.trans ?_ (lineUnit_value (A := A) y i)
    exact congrFun (LinearMap.congr_fun (HolBundle.ProductBundle.read A 1 () x) _) i
  rw [h₁,one_smul]

variable (G : HolBundle.Object A r)

/-- Contraction of the section `s` with the form `κ ⊗ t`. -/
theorem wedge_toForm (p : ℕ) (s : sec G.sheaf U) (κ : sec (Tangent.omega h p) U)
    (t : sec (Dual.bundle G.data).sheaf U) (g : A.Ring U)
    (hg : ∀ y : U, g.val y = (show Module.Dual ℂ (G.V y.val) from
      (Dual.bundle G.data).data.predicate.ev t y) (G.data.predicate.ev s y)) :
    wedge (Partners.evaluation G.data) (G.data.functionEncoding.toForm U (G.data.fromSheaf U s))
      ((Tangent.omegaEncoding h p (Dual.bundle G.data)).toForm U
        ((Tangent.valued h p (Dual.bundle G.data)).data.fromSheaf U
          ((Tangent.omegaTensor h p (Dual.bundle G.data)).hom.val.app (op U) (pureTensor κ t))))
      (Nat.zero_add 0) =
      (Tangent.omegaEncoding h p (Line.trivial A)).toForm U
        ((Tangent.valued h p (Line.trivial A)).data.fromSheaf U
          ((Tangent.omegaTrivial h p).inv.val.app (op U) (g • κ))) := by
  refine form_ext_display (Dual.bundle G.data).data fun a ↦ (display a.val).ext fun x hx i ↦ ?_
  have hu : x ∈ U := a.property hx
  refine (Form.point_eq _ (display a.val) a.property hx i).symm.trans
    (Eq.trans ?_ (Form.point_eq _ (display a.val) a.property hx i))
  refine (point_wedge _ _ _ _ a hx i).trans ?_
  let y : U := ⟨x,hu⟩
  let D := (Dual.bundle G.data).data
  let σ : G.V x := G.data.predicate.ev s y
  let τ : Module.Dual ℂ (G.V x) := D.predicate.ev t y
  let κ' := Tangent.readAt h p a.val.chart x ((Tangent.forms h p).data.predicate.ev κ y)
  let b := (Partners.evaluation G.data).flip.display a.val
  have hs (j : Fin r) : (show Bidegree.Alg a.val.dim from
      Form.point (G.data.functionEncoding.toForm U (G.data.fromSheaf U s)) b x j) =
        Bidegree.WithFrame.unitForm a.val.dim (b.frame.read x σ j) :=
    G.data.functionEncoding.toForm_apply _ b hx hu j
  have ht (j : Fin r) : Form.point ((Tangent.omegaEncoding h p (Dual.bundle G.data)).toForm U
      ((Tangent.valued h p (Dual.bundle G.data)).data.fromSheaf U
        ((Tangent.omegaTensor h p (Dual.bundle G.data)).hom.val.app (op U) (pureTensor κ t))))
          a.val x j = a.val.frame.read x τ j • κ' := by
    refine ((Tangent.omegaEncoding h p (Dual.bundle G.data)).toForm_apply _ a.val hx hu j).trans ?_
    have hv := Tensor.iso_pure (Tangent.forms h p).data D κ t y
    refine (congrArg (fun z ↦ Tangent.readAt h p a.val.chart x (a.val.extract x j z)) hv).trans ?_
    refine (congrArg (Tangent.readAt h p a.val.chart x) (a.val.extract_pure j _ _)).trans ?_
    exact map_smul _ _ _
  have hr : Form.point ((Tangent.omegaEncoding h p (Line.trivial A)).toForm U
      ((Tangent.valued h p (Line.trivial A)).data.fromSheaf U
        ((Tangent.omegaTrivial h p).inv.val.app (op U) (g • κ)))) (display a.val) x i =
          g.val y • κ' := by
    refine (point_omegaTrivial h p (g • κ) a.val hx hu i).trans ?_
    have h₂ : (Tangent.forms h p).data.predicate.ev (g • κ) y =
        g.val y • (Tangent.forms h p).data.predicate.ev κ y := rfl
    rw [h₂]
    exact map_smul _ _ _
  refine Eq.trans ?_ hr.symm
  refine (Finset.sum_congr rfl fun j _ ↦ congrArg₂ (· * ·) (hs j) (ht j)).trans ?_
  have hj (j : Fin r) : Bidegree.WithFrame.unitForm a.val.dim (b.frame.read x σ j) *
      (a.val.frame.read x τ j • κ') = (b.frame.read x σ j * a.val.frame.read x τ j) • κ' := by
    rw [Bidegree.WithFrame.unitForm_apply,smul_mul_assoc,one_mul,smul_smul]
  refine (Finset.sum_congr rfl fun j _ ↦ hj j).trans ?_
  rw [← Finset.sum_smul,hg y]
  exact congrArg (· • κ') (sum_dual_read G.data a.val hx σ τ)

/-- The value of a linear form on the coefficients, read in the dual bundle. -/
theorem dualSheaf_value {N : Serre.Coefficients A} (u : N ≅ G.sheaf)
    (φ : (InternalHom.dual N).val.obj (op U)) (s : N.val.obj (op U)) (y : U) :
    (show Module.Dual ℂ (G.V y.val) from (Dual.bundle G.data).data.predicate.ev
      ((Serre.dualSheaf u).hom.val.app (op U) φ) y) (G.data.predicate.ev (u.hom.val.app (op U) s) y) =
        (show A.Ring U from InternalHom.eval φ le_rfl s).val y := by
  let t := (Serre.dualSheaf u).hom.val.app (op U) φ
  have h₁ := Dual.iso_apply G.data t le_rfl (u.hom.val.app (op U) s) y
  let ψ := ((InternalHom.dualFunctor _).mapIso u.op).inv.val.app (op U) φ
  have h₂ : (Dual.iso G.data).hom.val.app (op U) t = ψ :=
    congrArg (fun k : InternalHom.dual G.sheaf ⟶ InternalHom.dual G.sheaf ↦ (k.val.app (op U)).hom ψ)
      (Dual.iso G.data).inv_hom_id
  have h₃ : u.inv.val.app (op U) (u.hom.val.app (op U) s) = s :=
    congrArg (fun k : N ⟶ N ↦ (k.val.app (op U)).hom s) u.hom_inv_id
  rw [h₂] at h₁
  refine h₁.symm.trans ?_
  exact congrArg (fun z ↦ (show A.Ring U from InternalHom.eval φ le_rfl z).val y) h₃

end ComplexGeometry.ANNSComparison.FormSheaf
