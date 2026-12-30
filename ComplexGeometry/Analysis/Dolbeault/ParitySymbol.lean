module

public import ComplexGeometry.Analysis.Dolbeault.FirstOrderSymbol
public import ComplexGeometry.Analysis.Dolbeault.ParityCoordinates
public import ComplexGeometry.Analysis.Dolbeault.ProductSections
public import ComplexGeometry.Analysis.Dolbeault.FirstJet

/-! # Normal parity coordinates and the Dolbeault commutator

The formulas use the actual finite form operator and global smooth sections. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ANNS.ChapterIII.Bidegree.WithFrame.Connection.Radial
open ANNS.ChapterIII.Bidegree.FiberHodge ANNS.ChapterIII.OneOne
open ComplexGeometry.DolCoordinates ComplexGeometry.DolParityCoordinates
open ComplexGeometry.DolFirstOrder ComplexGeometry.FrechetOperator
open scoped ContDiff Manifold Classical ComplexConjugate

namespace ComplexGeometry.DolParitySymbol

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {b : A.Pure n}

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruction of the point coordinates is the value of the actual form column. -/
theorem vector_eval_column (a : P.Inside ⊤) (x : X) (hx : x ∈ a.val.base)
    {p q : ℕ} (v : P.Form ⊤ p q) :
    vector (eval a.val x v) = value (a.val.e x) (column a v) := by
  rw [eval_expand a.val x hx (show x ∈ (⊤ : Opens X) from trivial) v]
  funext j
  rw [Form.point_eq v a.val a.property hx]
  rfl

variable [T2Space X] [CompactSpace X]
  (g : Fundamental.Metric b) (h : P.Metric)
  {f : X → ℝ} (hf : P.SmoothOn ⊤ (Complex.ofReal ∘ f))
  (a : P.Inside ⊤) {z : H a.val.dim} (hz : z ∈ a.val.domain)

include hz in
/-- The actual positive-degree Dolbeault commutators sum to the normal
wedge-minus-contraction operator on the sum of their input columns. -/
theorem sum_positive_commutator {I : Type} [Fintype I] (q : I → ℕ)
    (v : ∀ i, P.Form ⊤ 0 (q i + 1)) (B : Mat a.val.dim)
    (e : pull ((a.val.baseMetric g).m z) B = 1) (l : Fin r) :
    (∑ i, back B (value z
      (column a (P.dbar ⊤ 0 (q i + 1) (hf.mul (v i))) +
       column a (Hodge.dagger g h 0 (q i) (hf.mul (v i))) -
       (hf.read a).val z •
        (column a (P.dbar ⊤ 0 (q i + 1) (v i)) +
         column a (Hodge.dagger g h 0 (q i) (v i)))) l)) =
    (symbolPlus .anti (dualSide .anti B (f ∘ a.val.e.symm) z) -
     symbolMinus .anti (dualSide .anti B (f ∘ a.val.e.symm) z))
      (∑ i, back B (value z (column a (v i)) l)) := by
  classical
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact normal_form_commutator g h hf a (v i) hz B e l


omit [T2Space X] [CompactSpace X] in
set_option backward.isDefEq.respectTransparency false in
/-- The normal parity coordinates of an actual smooth section obtained from
forms are the sum of the normal-coframe values of its homogeneous columns. -/
theorem forms_section_normal_coordinates {δ : ℕ} (hδ : δ < 2)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ee : F ≃L[ℂ] Model n r δ)
    (v : ∀ i : Fin (n + 1), P.Form ⊤ 0 (degree δ i)) (x : X)
    (G B : Mat n) (e : pull G B = 1) :
    (normalParityCoordinates hδ G B e
      (ee ((formsEquivSmoothSections b P 0 (degree δ) ee v).val x))).val =
      fun l ↦ ∑ i, back B (value ((fixedDisplay b P x).e x)
        (column ⟨fixedDisplay b P x, le_top⟩ (v i)) l) := by
  have hs : ee ((formsEquivSmoothSections b P 0 (degree δ) ee v).val x) =
      (fun i ↦ eval (fixedDisplay b P x) x (v i)) := by
    change ee (ee.symm (fun i ↦ eval (fixedDisplay b P x) x (v i))) = _
    exact ee.apply_symm_apply _
  rw [hs]
  change backColumns B (parityCoordinates hδ (fun i ↦
    eval (fixedDisplay b P x) x (v i))).val = _
  rw [parityCoordinates_apply]
  funext l
  change back B ((∑ i, vector (eval (fixedDisplay b P x) x (v i))) l) = _
  rw [Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun w ↦ back B (w l))
    (vector_eval_column ⟨fixedDisplay b P x, le_top⟩ x (fixedDisplay_mem b P x) (v i))


include hz in
omit [T2Space X] [CompactSpace X] in
/-- The degree-zero commutator is the full wedge-minus-contraction symbol,
since contraction annihilates a zero-degree input. -/
theorem zero_commutator_full (v₀ : P.Form ⊤ 0 0) (B : Mat a.val.dim) (l : Fin r) :
    back B (value z (column a (P.dbar ⊤ 0 0 (hf.mul v₀)) -
      (hf.read a).val z • column a (P.dbar ⊤ 0 0 v₀)) l) =
    (symbolPlus .anti (dualSide .anti B (f ∘ a.val.e.symm) z) -
     symbolMinus .anti (dualSide .anti B (f ∘ a.val.e.symm) z))
      (back B (value z (column a v₀) l)) := by
  have ht : ofType 0 0 (back B (value z (column a v₀) l)) := by
    apply back_type
    exact evaluate_type (Form.degree v₀ a.val a.property l) hz
  have hzero : symbolMinus .anti (dualSide .anti B (f ∘ a.val.e.symm) z)
      (back B (value z (column a v₀) l)) = 0 := by
    simp only [symbolMinus, LinearMap.sum_apply, LinearMap.smul_apply]
    apply Finset.sum_eq_zero
    intro i _
    change _ • ca i _ = 0
    rw [DolbeaultSymbol.ca_zero i ht, smul_zero]
  rw [LinearMap.sub_apply, hzero, sub_zero]
  exact normal_form_commutator_zero hf a hz v₀ B l


omit [T2Space X] [CompactSpace X] in
/-- Taking display columns commutes with addition. -/
theorem column_add (a : P.Inside ⊤) {p q : ℕ} (v w : P.Form ⊤ p q) :
    column a (v + w) = column a v + column a w := rfl

/-- The values of the actual finite operator are the sum of all raising terms
and all available lowering terms. -/
theorem finite_operator_value_sum
    (u : ∀ i : Fin (n+1), P.Form ⊤ 0 (evenDegree i)) (l : Fin r) :
    (∑ i : Fin (n+1), value z (column a (DolFinite.finiteFormOperator g h 0 u i)) l) =
    (∑ i : Fin (n+1), value z (column a (P.dbar ⊤ 0 (evenDegree i) (u i))) l) +
    ∑ i : Fin n, value z (column a
      (Hodge.dagger g h 0 (evenDegree i.castSucc + 1) (u i.succ))) l := by
  classical
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hl : DolFinite.finiteFormOperator g h 0 u (Fin.last n) =
      P.dbar ⊤ 0 (evenDegree (Fin.last n)) (u (Fin.last n)) :=
    DolFirstJet.finite_form_last P g h 0 u (Fin.last n) rfl
  rw [hl]
  have hi (i : Fin n) :
      value z (column a (DolFinite.finiteFormOperator g h 0 u i.castSucc)) l =
      value z (column a (P.dbar ⊤ 0 (evenDegree i.castSucc) (u i.castSucc))) l +
      value z (column a (Hodge.dagger g h 0 (evenDegree i.castSucc + 1) (u i.succ))) l := by
    rw [DolFirstJet.finite_form_interior P g h 0 u i.castSucc (by simp)]
    rw [column_add, map_add]
    rfl
  simp_rw [hi, Finset.sum_add_distrib]
  abel


include hz in
/-- The zero-degree input and an arbitrary finite family of positive-degree
inputs together satisfy the normal-coframe commutator identity. -/
theorem sum_all_commutator {I : Type} [Fintype I] (q : I → ℕ)
    (v₀ : P.Form ⊤ 0 0) (v : ∀ i, P.Form ⊤ 0 (q i + 1))
    (B : Mat a.val.dim) (e : pull ((a.val.baseMetric g).m z) B = 1) (l : Fin r) :
    back B (value z (column a (P.dbar ⊤ 0 0 (hf.mul v₀)) -
      (hf.read a).val z • column a (P.dbar ⊤ 0 0 v₀)) l) +
    (∑ i, back B (value z
      (column a (P.dbar ⊤ 0 (q i + 1) (hf.mul (v i))) +
       column a (Hodge.dagger g h 0 (q i) (hf.mul (v i))) -
       (hf.read a).val z •
        (column a (P.dbar ⊤ 0 (q i + 1) (v i)) +
         column a (Hodge.dagger g h 0 (q i) (v i)))) l)) =
    (symbolPlus .anti (dualSide .anti B (f ∘ a.val.e.symm) z) -
     symbolMinus .anti (dualSide .anti B (f ∘ a.val.e.symm) z))
      (back B (value z (column a v₀) l) +
       ∑ i, back B (value z (column a (v i)) l)) := by
  rw [map_add, ← zero_commutator_full hf a hz v₀ B l,
    ← sum_positive_commutator g h hf a hz q v B e l]


include hz in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The commutator of the actual finite even-to-odd form operator is the
normal wedge-minus-contraction symbol on the sum of the even input columns. -/
theorem finite_form_normal_commutator
    (u : ∀ i : Fin (n+1), P.Form ⊤ 0 (evenDegree i))
    (B : Mat a.val.dim) (e : pull ((a.val.baseMetric g).m z) B = 1) (l : Fin r) :
    back B ((∑ i : Fin (n+1), value z
      (column a (DolFinite.finiteFormOperator g h 0 (fun i ↦ hf.mul (u i)) i)) l) -
      (hf.read a).val z • (∑ i : Fin (n+1), value z
        (column a (DolFinite.finiteFormOperator g h 0 u i)) l)) =
    (symbolPlus .anti (dualSide .anti B (f ∘ a.val.e.symm) z) -
     symbolMinus .anti (dualSide .anti B (f ∘ a.val.e.symm) z))
      (back B (∑ i : Fin (n+1), value z (column a (u i)) l)) := by
  classical
  have hout (w : ∀ i : Fin (n+1), P.Form ⊤ 0 (evenDegree i)) :
      back B (∑ i : Fin (n+1), value z
        (column a (DolFinite.finiteFormOperator g h 0 w i)) l) =
      (∑ i : Fin (n+1), back B (value z
        (column a (P.dbar ⊤ 0 (evenDegree i) (w i))) l)) +
      ∑ i : Fin n, back B (value z (column a
        (Hodge.dagger g h 0 (evenDegree i.castSucc + 1) (w i.succ))) l) := by
    rw [finite_operator_value_sum g h a w l, map_add, map_sum, map_sum]
  have h := sum_all_commutator g h hf a hz
    (fun i : Fin n ↦ evenDegree i + 1) (u 0) (fun i ↦ u i.succ) B e l
  simp only [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  have hin : back B (∑ i : Fin (n+1), value z (column a (u i)) l) =
      back B (value z (column a (u 0)) l) +
        ∑ i : Fin n, back B (value z (column a (u i.succ)) l) := by
    rw [Fin.sum_univ_succ, map_add, map_sum]
  rw [map_sub, map_smul, hout, hout, hin, map_add]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [smul_add, Finset.sum_add_distrib] at h
  simp only [smul_add, Finset.smul_sum]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, evenDegree] at h ⊢
  apply Eq.trans ?_ h
  abel


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- In the distinguished display, the actual section-operator commutator is
wedge minus contraction after the normal parity-coordinate identification. -/
theorem section_operator_normal_commutator
    {Fe Fo : Type} [NormedAddCommGroup Fe] [NormedSpace ℂ Fe]
    [NormedAddCommGroup Fo] [NormedSpace ℂ Fo]
    (ee : Fe ≃L[ℂ] Model n r 0) (eo : Fo ≃L[ℂ] Model n r 1)
    (s : smoothSections b P 0 (degree 0) ee) (x : X)
    (B : Mat n)
    (e : pull (((fixedDisplay b P x).baseMetric g).m ((fixedDisplay b P x).e x)) B = 1) :
    let G := ((fixedDisplay b P x).baseMetric g).m ((fixedDisplay b P x).e x)
    let ξ := dualSide .anti B (f ∘ (fixedDisplay b P x).e.symm) ((fixedDisplay b P x).e x)
    (normalParityCoordinates (by decide : 1 < 2) G B e
      (eo ((sectionOperator b P g h 0 ee eo
        (DolFirstJet.scalarSection (b := b) P 0 ee hf s)).val x))).val -
      (Complex.ofReal (f x)) • (normalParityCoordinates (by decide : 1 < 2) G B e
        (eo ((sectionOperator b P g h 0 ee eo s).val x))).val =
    DolbeaultSymbol.parityOperator ξ
      (normalParityCoordinates (by decide : 0 < 2) G B e (ee (s.val x))).val := by
  classical
  let a : P.Inside ⊤ := ⟨fixedDisplay b P x, le_top⟩
  let z := a.val.e x
  have ha : x ∈ a.val.base := fixedDisplay_mem b P x
  have hz : z ∈ a.val.domain := a.val.to_domain ha
  let w := (formsEquivSmoothSections b P 0 (degree 0) ee).symm s
  have hs : formsEquivSmoothSections b P 0 (degree 0) ee w = s :=
    (formsEquivSmoothSections b P 0 (degree 0) ee).apply_symm_apply s
  have hin := forms_section_normal_coordinates (b := b) (P := P)
    (δ := 0) (by decide) ee w x _ B e
  rw [hs] at hin
  have hout := forms_section_normal_coordinates (b := b) (P := P)
    (δ := 1) (by decide) eo (DolFinite.finiteFormOperator g h 0 w) x _ B e
  have hmul := forms_section_normal_coordinates (b := b) (P := P)
    (δ := 1) (by decide) eo
    (DolFinite.finiteFormOperator g h 0 (fun i ↦ hf.mul (w i))) x _ B e
  have ho : sectionOperator b P g h 0 ee eo s =
      formsEquivSmoothSections b P 0 (degree 1) eo
        (DolFinite.finiteFormOperator g h 0 w) := by
    rw [sectionOperator_apply]
    rfl
  have hm : sectionOperator b P g h 0 ee eo
      (DolFirstJet.scalarSection (b := b) P 0 ee hf s) =
      formsEquivSmoothSections b P 0 (degree 1) eo
        (DolFinite.finiteFormOperator g h 0 (fun i ↦ hf.mul (w i))) := by
    rw [sectionOperator_apply]
    change formsEquivSmoothSections b P 0 (degree 1) eo
      (DolFinite.finiteFormOperator g h 0
        ((formsEquivSmoothSections b P 0 (degree 0) ee).symm
          (formsEquivSmoothSections b P 0 (degree 0) ee (fun i ↦ hf.mul (w i))))) = _
    rw [(formsEquivSmoothSections b P 0 (degree 0) ee).symm_apply_apply]
  dsimp only
  rw [hm, ho]
  simp only [fixedDisplay_dim] at hmul hout hin ⊢
  rw [hmul, hout, hin]
  funext l
  change (∑ i, back B (value z (column a
    (DolFinite.finiteFormOperator g h 0 (fun i ↦ hf.mul (w i)) i)) l)) -
      (Complex.ofReal (f x)) • (∑ i, back B (value z (column a
        (DolFinite.finiteFormOperator g h 0 w i)) l)) =
    (symbolPlus .anti (dualSide .anti B (f ∘ a.val.e.symm) z) -
     symbolMinus .anti (dualSide .anti B (f ∘ a.val.e.symm) z))
      (∑ i, back B (value z (column a (w i)) l))
  have hc := finite_form_normal_commutator g h hf a hz w B e l
  rw [map_sub, map_smul, map_sum, map_sum, map_sum] at hc
  rw [hf.read_eq a hz, a.val.e.left_inv (a.val.source ha)] at hc
  exact hc

end ComplexGeometry.DolParitySymbol
