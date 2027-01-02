module

import ComplexGeometry.Sheaf.Cohomology.Cup.Iterate
public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Coefficients
public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.WedgeSheaf
public import ComplexGeometry.Sheaf.Cohomology.Cup.Basic

/-!
# The cup product of Dolbeault classes

Let `x` and `y` be classes given by closed forms `v` of type `(0,q)` and `w` of
type `(k,l)` with values in two bundles paired by evaluation. If the evaluation of
the coefficients is the contraction of holomorphic forms, then the evaluation of
`x ∪ y` is the class of `v ∧ w`, with `v` on the left and without a sign.
-/

@[expose] public noncomputable section

open TopologicalSpace CategoryTheory CategoryTheory.Limits Opposite IsManifold
open scoped ContDiff Manifold Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII
open HolBundle HolBundle.Presentation
open ComplexGeometry.ANNSComparison.ScalarForm

namespace ComplexGeometry.ANNSComparison.FormSheaf

open HolomorphicModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The sign of the comparison in degree `q + l`. -/
theorem sign_add (q l : ℕ) : ResolutionSign.sign (q + l) =
    (-1 : ℤ) ^ (q * l) * (ResolutionSign.sign q * ResolutionSign.sign l) := by
  induction l with
  | zero =>
    change ResolutionSign.sign q = (-1) ^ 0 * (ResolutionSign.sign q * (-1) ^ 0)
    simp
  | succ l ih =>
    rw [← Nat.add_assoc,ResolutionSign.sign_succ,ih,ResolutionSign.sign_succ,
      show q + l + 1 = q + (l + 1) by ring,show q * (l + 1) = q * l + q by ring,pow_add,pow_add]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} {e : E ≃L[ℂ] (Fin n → ℂ)} {r : ℕ}
variable {V W : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) V)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) W)]
variable {P : Presentation (coordinateAtlas E M e) V r} {Q : Presentation (coordinateAtlas E M e) W r}
variable (B : Partners P Q) {k q l m : ℕ}

variable {N D : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

/-- Contraction with values in closed scalar forms, for coefficients read as
holomorphic forms. -/
def contractCoefficients (a : N ⟶ closedFormSheaf E M e P 0 0) (j : ℕ) :
    moduleTensor N (closedFormSheaf E M e Q k j) ⟶
      closedFormSheaf E M e (trivialLine _) k j :=
  moduleTensorMap a (𝟙 _) ≫ (contractClosedBilinear E M e B k j).lift

theorem contractCoefficients_sectionTensor (a : N ⟶ closedFormSheaf E M e P 0 0) {U : Opens M}
    (s : onOpen N U) (w : onOpen (closedFormSheaf E M e Q k l) U) :
    (contractCoefficients B a l).val.app (op U) (sectionTensor s w) =
      (contractClosedBilinear E M e B k l).map U (a.val.app (op U) s) w :=
  (congrArg ((contractClosedBilinear E M e B k l).lift.val.app (op U))
    (moduleTensorMap_sectionTensor a (𝟙 _) s w)).trans
      ((contractClosedBilinear E M e B k l).lift_sectionTensor _ _)

theorem contractClosedBilinear_restrict (w : closedSubmodule Q k l ⊤) {U : Opens M}
    (v : onOpen (closedFormSheaf E M e P 0 0) U) :
    (contractClosedBilinear E M e B k l).map U v
      (restrict (closedFormSheaf E M e Q k l) (le_top : U ≤ ⊤) w) =
        (wedgeClosed E M e B 0 w).val.app (op U) v := rfl

/-- The map `s ↦ s ⊗ w` followed by the contraction is the product with `w` of the
form given by `s`. -/
theorem tensorSectionRight_contract (a : N ⟶ closedFormSheaf E M e P 0 0)
    (w : closedSubmodule Q k l ⊤) :
    tensorSectionRight N (B := closedFormSheaf E M e Q k l) w ≫ contractCoefficients B a l =
      a ≫ wedgeClosed E M e B 0 w := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ ?_))
  have h₁ := congrArg ((contractCoefficients B a l).val.app (op U.unop))
    (tensorSectionRight_app (A := N) (B := closedFormSheaf E M e Q k l) w (U := U.unop) s)
  have h₂ := contractCoefficients_sectionTensor B a s
    (restrict (closedFormSheaf E M e Q k l) (le_top : U.unop ≤ ⊤) w)
  exact h₁.trans (h₂.trans (contractClosedBilinear_restrict B w (a.val.app (op U.unop) s)))

theorem wedgeClosed_app_top (v : closedSubmodule P 0 q ⊤) (w : closedSubmodule Q k l ⊤) :
    ((wedgeClosed E M e B q w).val.app (op ⊤) v : closedSubmodule (trivialLine _) k (l + q) ⊤).val =
      wedge B v.val w.val (Nat.add_comm q l) :=
  congrArg (fun u ↦ wedge B v.val u (Nat.add_comm q l))
    (show Q.restrictForm k l le_top w.val = w.val from Subtype.ext rfl)

theorem wedgeClosed_closedClass (v : ANNS.NonnegativeCohomology.cycles (P.dbar ⊤ 0) q)
    (w : ANNS.NonnegativeCohomology.cycles (Q.dbar ⊤ k) l) :
    moduleCohomologyMap 0 (wedgeClosed E M e B q ⟨w.val,w.property⟩) (closedClass E M e P 0 q v) =
      closedClass E M e (trivialLine _) k (l + q) (wedgeCycle B v w (Nat.add_comm q l)) := by
  apply (moduleCohomologyZero _).injective
  rw [moduleCohomologyZero_naturality]
  refine Eq.trans ?_ (AddEquiv.apply_symm_apply (moduleCohomologyZero _) _).symm
  refine (congrArg ((wedgeClosed E M e B q ⟨w.val,w.property⟩).val.app (op ⊤))
    (AddEquiv.apply_symm_apply (moduleCohomologyZero _) _)).trans ?_
  exact Subtype.ext (wedgeClosed_app_top B ⟨v.val,v.property⟩ ⟨w.val,w.property⟩)

variable [IsTensorExact N]

/-- The contracted product of iterated connecting maps of closed forms. -/
theorem contract_cup_closedIterate (a : N ⟶ closedFormSheaf E M e P 0 0)
    (x : moduleCohomology N q) (v : ANNS.NonnegativeCohomology.cycles (P.dbar ⊤ 0) q)
    (w : ANNS.NonnegativeCohomology.cycles (Q.dbar ⊤ k) l) (h : q + l = m)
    (hx : moduleCohomologyMap q a x = closedIterate E M e P 0 q (closedClass E M e P 0 q v)) :
    moduleCohomologyMap m (contractCoefficients B a 0)
      (moduleCup h x (closedIterate E M e Q k l (closedClass E M e Q k l w))) =
        (-1 : ℂ) ^ (q * l) • closedIterate E M e (trivialLine _) k m
          (closedClass E M e (trivialLine _) k m (wedgeCycle B v w h)) := by
  have key (j : ℕ) (hj : l + q = j) (hq : q + l = j) :
      moduleIterate (shortExact E M e (trivialLine _) k) q l j hj
        (closedClass E M e (trivialLine _) k j (wedgeCycle B v w hq)) =
      moduleCohomologyMap q (contractCoefficients B a l)
        (moduleCup (add_zero q) x (closedClass E M e Q k l w)) := by
    subst hj
    have h₁ := congrArg (moduleCohomologyMap q (contractCoefficients B a l))
      (moduleCup_zero_right x (closedClass E M e Q k l w))
    have hw : moduleCohomologyZero _ (closedClass E M e Q k l w) =
        (⟨w.val,w.property⟩ : closedSubmodule Q k l ⊤) := AddEquiv.apply_symm_apply _ _
    rw [hw] at h₁
    let w' : closedSubmodule Q k l ⊤ := ⟨w.val,w.property⟩
    have h₂ : moduleCohomologyMap q (contractCoefficients B a l)
        (moduleCohomologyMap q (tensorSectionRight N (B := closedFormSheaf E M e Q k l) w') x) =
          moduleCohomologyMap q (wedgeClosed E M e B 0 w') (moduleCohomologyMap q a x) := by
      rw [← moduleCohomologyMap_comp,← moduleCohomologyMap_comp]
      exact congrArg (fun f ↦ moduleCohomologyMap q f x) (tensorSectionRight_contract B a w')
    have h₃ := moduleIterate_map (shortExact E M e P 0) (shortExact E M e (trivialLine _) k) l
      (fun i ↦ wedgeClosed E M e B i w') (fun i ↦ wedgeSmooth E M e B i w')
      (fun i ↦ wedgeClosed_inclusion E M e B i w') (fun i ↦ wedgeSmooth_differential E M e B i w')
      q 0 q (Nat.zero_add q) (closedClass E M e P 0 q v)
    refine Eq.trans ?_ (h₁.trans (h₂.trans
      ((congrArg (moduleCohomologyMap q (wedgeClosed E M e B 0 w')) hx).trans h₃))).symm
    exact congrArg (moduleIterate (shortExact E M e (trivialLine _) k) q l (l + q) rfl)
      (wedgeClosed_closedClass B v w).symm
  have hx {D₁ D₂ F : SheafOfModules.{0} (holomorphicStructureSheaf E M)} (g : D₁ ⟶ D₂)
      (c : moduleTensor _ D₂ ⟶ F) : moduleTensorMap a (𝟙 D₁) ≫ moduleTensorMap (𝟙 _) g ≫ c =
        moduleTensorMap (𝟙 N) g ≫ moduleTensorMap a (𝟙 D₂) ≫ c := by
    rw [← Category.assoc,← moduleTensorMap_exchange,Category.assoc]
  subst h
  have hs := moduleCup_iterate_right (shortExact E M e Q k) (shortExact E M e (trivialLine _) k)
    (contractCoefficients B a) (fun j ↦ moduleTensorMap a (𝟙 _) ≫
      (contractSmoothBilinear E M e B k j).lift) ?_ ?_ x l 0 l (q + l) (Nat.zero_add l)
      (Nat.add_comm l q) (closedClass E M e Q k l w)
      (closedClass E M e (trivialLine _) k (q + l) (wedgeCycle B v w rfl))
      (key (q + l) (Nat.add_comm l q) rfl).symm
  · exact hs
  · intro j
    exact (congrArg (moduleTensorMap a (𝟙 _) ≫ ·) (contractClosed_inclusion E M e B k j)).trans
      (hx (inclusion E M e Q k j) _)
  · intro j
    exact (congrArg (moduleTensorMap a (𝟙 _) ≫ ·) (contractSmooth_differential E M e B k j)).trans
      (hx (differential E M e Q k j) _)

section Encoded

variable [T2Space M] [CompactSpace M] {r₁ r₂ r₃ : ℕ}
  {G G' : HolBundle.Object (coordinateAtlas E M e) r}
  {F₁ : HolBundle.Object (coordinateAtlas E M e) r₁} {F₂ : HolBundle.Object (coordinateAtlas E M e) r₂}
  {F₃ : HolBundle.Object (coordinateAtlas E M e) r₃}
  {K : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

/-- The evaluation of the cup product of the classes of closed forms `v` of type
`(0,q)` and `w` of type `(k,l)` is the class of `v ∧ w`, without a sign. The
hypothesis `hev` says that the evaluation of the coefficients is the contraction
of holomorphic forms. -/
theorem encodedEquiv_cup (B : Partners G.data G'.data) (C₁ : G.data.Encoding F₁.data 0)
    (i₁ : changeBase E M e N ≅ F₁.sheaf) (C₂ : G'.data.Encoding F₂.data k)
    (i₂ : changeBase E M e D ≅ F₂.sheaf)
    (C₃ : (Line.trivial (coordinateAtlas E M e)).data.Encoding F₃.data k)
    (i₃ : changeBase E M e K ≅ F₃.sheaf) (ev : moduleTensor N D ⟶ K)
    (hev : ev ≫ (coefficientIso E M e C₃ i₃).hom =
      moduleTensorMap (coefficientIso E M e C₁ i₁).hom (coefficientIso E M e C₂ i₂).hom ≫
        (contractClosedBilinear E M e B k 0).lift)
    (v : ANNS.NonnegativeCohomology.cycles (G.data.dbar ⊤ 0) q)
    (w : ANNS.NonnegativeCohomology.cycles (G'.data.dbar ⊤ k) l) (h : q + l = m) :
    moduleCohomologyMap m ev (moduleCup h
      (encodedEquiv E M e G N C₁ i₁ q
        (ANNS.NonnegativeCohomology.classOf _ (fun _ v ↦ G.data.dbar_square v) q v))
      (encodedEquiv E M e G' D C₂ i₂ l
        (ANNS.NonnegativeCohomology.classOf _ (fun _ v ↦ G'.data.dbar_square v) l w))) =
      encodedEquiv E M e (Line.trivial _) K C₃ i₃ m (ANNS.NonnegativeCohomology.classOf _
        (fun _ v ↦ (trivialLine (coordinateAtlas E M e)).dbar_square (p := k) v) m (wedgeCycle B v w h)) := by
  let x := encodedEquiv E M e G N C₁ i₁ q
    (ANNS.NonnegativeCohomology.classOf _ (fun _ v ↦ G.data.dbar_square v) q v)
  let y := encodedEquiv E M e G' D C₂ i₂ l
    (ANNS.NonnegativeCohomology.classOf _ (fun _ v ↦ G'.data.dbar_square v) l w)
  let Φ₁ := (coefficientIso E M e C₁ i₁).hom
  let Φ₂ := (coefficientIso E M e C₂ i₂).hom
  let Φ₃ := (coefficientIso E M e C₃ i₃).hom
  let s (j : ℕ) : ℂ := (ResolutionSign.sign j : ℤ)
  have ss (j : ℕ) : s j * s j = 1 := by
    change ((ResolutionSign.sign j : ℤ) : ℂ) * ((ResolutionSign.sign j : ℤ) : ℂ) = 1
    rw [← Int.cast_mul,ResolutionSign.sign_sq,Int.cast_one]
  have hx : moduleCohomologyMap q Φ₁ x =
      s q • closedIterate E M e G.data 0 q (closedClass E M e G.data 0 q v) :=
    (encodedEquiv_classOf E M e C₁ i₁ q v).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm
  have hy : moduleCohomologyMap l Φ₂ y =
      s l • closedIterate E M e G'.data k l (closedClass E M e G'.data k l w) :=
    (encodedEquiv_classOf E M e C₂ i₂ l w).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm
  have hz := (encodedEquiv_classOf E M e C₃ i₃ m (wedgeCycle B v w h)).trans
    (Int.cast_smul_eq_zsmul ℂ _ _).symm
  have hx' : moduleCohomologyMap q Φ₁ (s q • x) =
      closedIterate E M e G.data 0 q (closedClass E M e G.data 0 q v) := by
    rw [map_smul,hx,smul_smul,ss,one_smul]
  have hy' : closedIterate E M e G'.data k l (closedClass E M e G'.data k l w) =
      moduleCohomologyMap l Φ₂ (s l • y) := by
    rw [map_smul,hy,smul_smul,ss,one_smul]
  have hc := contract_cup_closedIterate B Φ₁ (s q • x) v w h hx'
  have hm : moduleTensorMap (𝟙 N) Φ₂ ≫ contractCoefficients B Φ₁ 0 = ev ≫ Φ₃ := by
    refine Eq.trans ?_ hev.symm
    unfold contractCoefficients
    rw [← Category.assoc,← moduleTensorMap_comp,Category.id_comp,Category.comp_id]
  have hb : moduleCup h (s q • x) (s l • y) = (s q * s l) • moduleCup h x y := by
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm]
  rw [hy',moduleCup_map_right,← moduleCohomologyMap_comp,hm,moduleCohomologyMap_comp,hb,
    map_smul,map_smul] at hc
  have hi : Function.Injective (moduleCohomologyMap m Φ₃) :=
    (moduleCohomologyEquiv m (coefficientIso E M e C₃ i₃)).injective
  apply hi
  refine Eq.trans ?_ hz.symm
  have hs : s m = s q * s l * (-1 : ℂ) ^ (q * l) := by
    subst h
    change ((ResolutionSign.sign (q + l) : ℤ) : ℂ) = _
    rw [sign_add]
    push_cast
    ring
  have hq : s q * s l * (s q * s l) = 1 := by
    rw [mul_mul_mul_comm,ss,ss,one_mul]
  have hf := congrArg ((s q * s l) • ·) hc
  refine Eq.trans ?_ (hf.trans ?_)
  · exact (((smul_smul _ _ _).trans (congrArg (· • _) hq)).trans (one_smul ℂ _)).symm
  · exact (smul_smul _ _ _).trans (congrArg (· • _) hs.symm)

end Encoded

end ComplexGeometry.ANNSComparison.FormSheaf
