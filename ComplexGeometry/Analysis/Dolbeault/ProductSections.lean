module

public import ComplexGeometry.Analysis.Dolbeault.ProductCore
import ComplexGeometry.Analysis.Dolbeault.Glue
import ComplexGeometry.Analysis.Dolbeault.ChartSmooth

/-! # Gluing coordinates for a finite family of form degrees -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open scoped ContDiff Manifold Classical

namespace ComplexGeometry.DolCoordinates

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)
  {I : Type} [Fintype I] (p : ℕ) (q : I → ℕ)

set_option backward.isDefEq.respectTransparency false in
/-- A family of smooth, compatible product coordinates determines a unique family of forms. -/
theorem existsUnique_productForms
    (s : X → X → ProductModel (n := n) (r := r) p q)
    (hs : ∀ i, letI := DolbeaultRealAtlas.charted b
      ContMDiffOn 𝓘(ℝ,DolbeaultRealAtlas.RealModel n)
        𝓘(ℝ,ProductModel (n := n) (r := r) p q) ∞ (s i)
        ((fixedDisplay b P i).base : Set X))
    (compat : ∀ i j x, x ∈ (fixedDisplay b P i).base →
      x ∈ (fixedDisplay b P j).base → productTransition b P p q i j x (s j x) = s i x) :
    ∃! v : ∀ k, P.Form ⊤ p (q k),
      ∀ i x, x ∈ (fixedDisplay b P i).base → ∀ k, eval (fixedDisplay b P i) x (v k) = s i x k := by
  have hc : ∀ k, ∃! v : P.Form ⊤ p (q k),
      ∀ i x, x ∈ (fixedDisplay b P i).base → eval (fixedDisplay b P i) x v = s i x k := by
    intro k
    apply existsUnique_global (fixedDisplay b P) (fun i x ↦ s i x k)
    · intro i
      let := DolbeaultRealAtlas.charted b
      simpa only [Function.comp_def] using
        (DolbeaultRealAtlas.contMDiffOn_iff_display b (fixedDisplay b P i)
          (fun x ↦ s i x k)).mp ((contMDiffOn_pi_module_iff.mp (hs i)) k)
    · intro i j x hi hj
      exact congrFun (compat i j x hi hj) k
    · exact fixedDisplay_cover b P
  choose v hv hvu using hc
  refine ⟨v, ?_, ?_⟩
  · intro i x hx k
    exact hv k i x hx
  · intro w hw
    funext k
    apply hvu k (w k)
    intro i x hx
    exact hw i x hx k

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (e : F ≃L[ℂ] ProductModel (n := n) (r := r) p q)

/-- The section obtained by evaluating each global form at the distinguished display. -/
def formsSection (v : ∀ k, P.Form ⊤ p (q k)) (x : X) :
    (productCore b P p q e).Fiber x :=
  e.symm (fun k ↦ eval (fixedDisplay b P x) x (v k))

set_option backward.isDefEq.respectTransparency false in
/-- In each core trivialization, the section has the displayed coordinates. -/
theorem formsSection_localTriv (v : ∀ k, P.Form ⊤ p (q k)) (i x : X)
    (hx : x ∈ (fixedDisplay b P i).base) :
    ((productCore b P p q e).localTriv i ⟨x, formsSection b P p q e v x⟩).2 =
      e.symm (fun k ↦ eval (fixedDisplay b P i) x (v k)) := by
  change e.symm (productTransition b P p q i x x
    (e (e.symm (fun k ↦ eval (fixedDisplay b P x) x (v k))))) = _
  rw [e.apply_symm_apply]
  congr 1
  funext k
  rw [productTransition_apply]
  exact transition_apply (fixedDisplay b P i) (fixedDisplay b P x) x hx
    (fixedDisplay_mem b P x) trivial (v k)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The coordinates of the constructed section are real smooth in each core chart. -/
theorem formsSection_localTriv_smooth (v : ∀ k, P.Form ⊤ p (q k)) (i : X) :
    letI := DolbeaultRealAtlas.charted b
    ContMDiffOn 𝓘(ℝ,DolbeaultRealAtlas.RealModel n) 𝓘(ℝ,F) ∞
      (fun x ↦ ((productCore b P p q e).localTriv i
        ⟨x, formsSection b P p q e v x⟩).2) ((fixedDisplay b P i).base : Set X) := by
  let := DolbeaultRealAtlas.charted b
  have h : ContMDiffOn 𝓘(ℝ,DolbeaultRealAtlas.RealModel n)
      𝓘(ℝ,ProductModel (n := n) (r := r) p q) ∞
      (fun x ↦ (show ProductModel (n := n) (r := r) p q from
        fun k ↦ eval (fixedDisplay b P i) x (v k))) ((fixedDisplay b P i).base : Set X) := by
    apply contMDiffOn_pi_module_iff.mpr
    intro k
    have hk := eval_contMDiffOn b (fixedDisplay b P i) (v k)
    simp only [fixedDisplay_dim] at hk
    exact hk.mono (fun x hx ↦ ⟨hx, trivial⟩)
  apply (((e.symm.toContinuousLinearMap).restrictScalars ℝ).contMDiff.comp_contMDiffOn h).congr
  intro x hx
  exact formsSection_localTriv b P p q e v i x hx

/-- Sections whose coordinates are real smooth in every core trivialization. -/
def smoothSections : Submodule ℂ (∀ x, (productCore b P p q e).Fiber x) where
  carrier := {s | ∀ i, letI := DolbeaultRealAtlas.charted b
    ContMDiffOn 𝓘(ℝ,DolbeaultRealAtlas.RealModel n) 𝓘(ℝ,F) ∞
      (fun x ↦ ((productCore b P p q e).localTriv i ⟨x,s x⟩).2)
      ((fixedDisplay b P i).base : Set X)}
  zero_mem' := by
    intro i
    let := DolbeaultRealAtlas.charted b
    change ContMDiffOn _ _ _ (fun x ↦ modelTransition b P p q e x i x 0) _
    simpa only [map_zero] using (contMDiffOn_const : ContMDiffOn
      𝓘(ℝ,DolbeaultRealAtlas.RealModel n) 𝓘(ℝ,F) ∞ (fun _ : X ↦ (0 : F)) _)
  add_mem' := by
    intro s t hs ht i
    let := DolbeaultRealAtlas.charted b
    change ContMDiffOn _ _ _ (fun x ↦ modelTransition b P p q e x i x (s x + t x)) _
    have hsi := hs i
    have hti := ht i
    change ContMDiffOn _ _ _ (fun x ↦ modelTransition b P p q e x i x (s x)) _ at hsi
    change ContMDiffOn _ _ _ (fun x ↦ modelTransition b P p q e x i x (t x)) _ at hti
    apply (hsi.add hti).congr
    intro x hx
    exact map_add _ _ _
  smul_mem' := by
    intro c s hs i
    let := DolbeaultRealAtlas.charted b
    change ContMDiffOn _ _ _ (fun x ↦ modelTransition b P p q e x i x (c • s x)) _
    have hsi := hs i
    change ContMDiffOn _ _ _ (fun x ↦ modelTransition b P p q e x i x (s x)) _ at hsi
    apply (((c • ContinuousLinearMap.id ℂ F).restrictScalars ℝ).contMDiff.comp_contMDiffOn hsi).congr
    intro x hx
    change (modelTransition b P p q e x i x) (c • (s x : F)) =
      c • (modelTransition b P p q e x i x) (s x)
    exact map_smul _ _ _

/-- Point evaluation sends a family of forms to a smooth section. -/
def formsToSmoothSections : (∀ k, P.Form ⊤ p (q k)) →ₗ[ℂ] smoothSections b P p q e where
  toFun v := ⟨formsSection b P p q e v, formsSection_localTriv_smooth b P p q e v⟩
  map_add' v w := by
    apply Subtype.ext
    funext x
    change e.symm (fun k ↦ eval (fixedDisplay b P x) x ((v + w) k)) = _
    simp only [Pi.add_apply, map_add]
    change e.symm ((fun k ↦ eval (fixedDisplay b P x) x (v k)) +
      (fun k ↦ eval (fixedDisplay b P x) x (w k))) = _
    exact map_add _ _ _
  map_smul' c v := by
    apply Subtype.ext
    funext x
    change e.symm (fun k ↦ eval (fixedDisplay b P x) x ((c • v) k)) = _
    simp only [Pi.smul_apply, map_smul]
    change e.symm (c • (fun k ↦ eval (fixedDisplay b P x) x (v k))) = _
    exact map_smul _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Every smooth section comes from a unique family of global forms. -/
theorem formsToSmoothSections_bijective :
    Function.Bijective (formsToSmoothSections b P p q e) := by
  constructor
  · intro v w hv
    have he : ∀ x, formsSection b P p q e v x = formsSection b P p q e w x := by
      intro x
      exact congrFun (congrArg Subtype.val hv) x
    funext k
    apply Form.point_ext
    intro a x ha _ l
    apply point_eq_of_eval_eq a (fixedDisplay b P x) x ha (fixedDisplay_mem b P x) trivial trivial
    have h := congrArg (fun z : F ↦ e z k) (he x)
    simpa [formsSection] using h
  · intro t
    let s : X → X → ProductModel (n := n) (r := r) p q := fun i x ↦
      e (modelTransition b P p q e x i x (t.val x))
    have hs : ∀ i, letI := DolbeaultRealAtlas.charted b
        ContMDiffOn 𝓘(ℝ,DolbeaultRealAtlas.RealModel n)
          𝓘(ℝ,ProductModel (n := n) (r := r) p q) ∞ (s i)
          ((fixedDisplay b P i).base : Set X) := by
      intro i
      let := DolbeaultRealAtlas.charted b
      exact (e.toContinuousLinearMap.restrictScalars ℝ).contMDiff.comp_contMDiffOn (t.property i)
    have hc : ∀ i j x, x ∈ (fixedDisplay b P i).base →
        x ∈ (fixedDisplay b P j).base → productTransition b P p q i j x (s j x) = s i x := by
      intro i j x hi hj
      change productTransition b P p q i j x (e (modelTransition b P p q e x j x (t.val x))) =
        e (modelTransition b P p q e x i x (t.val x))
      change productTransition b P p q i j x (e (e.symm
        (productTransition b P p q j x x (e (t.val x))))) =
        e (e.symm (productTransition b P p q i x x (e (t.val x))))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact productTransition_comp b P p q i j x x hi hj (fixedDisplay_mem b P x) _
    obtain ⟨v,hv,_⟩ := existsUnique_productForms b P p q s hs hc
    refine ⟨v, ?_⟩
    apply Subtype.ext
    funext x
    change e.symm (fun k ↦ eval (fixedDisplay b P x) x (v k)) = t.val x
    have h : (fun k ↦ eval (fixedDisplay b P x) x (v k)) = s x x := by
      funext k
      exact hv x x (fixedDisplay_mem b P x) k
    rw [h]
    change e.symm (e (modelTransition b P p q e x x x (t.val x))) = t.val x
    rw [e.symm_apply_apply, modelTransition_self b P p q e x x (fixedDisplay_mem b P x)]

/-- Global forms and real-smooth sections of the product bundle are linearly equivalent. -/
def formsEquivSmoothSections : (∀ k, P.Form ⊤ p (q k)) ≃ₗ[ℂ] smoothSections b P p q e :=
  LinearEquiv.ofBijective (formsToSmoothSections b P p q e) (formsToSmoothSections_bijective b P p q e)

end ComplexGeometry.DolCoordinates
