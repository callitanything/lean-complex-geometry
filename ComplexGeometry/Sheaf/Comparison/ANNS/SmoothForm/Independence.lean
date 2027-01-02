module

public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Coefficients
import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Evaluation
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Dolbeault
public import ComplexGeometry.Sheaf.Module.Tensor.Maps
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Regular
public import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Global

/-!
# The Dolbeault comparison does not depend on linear coordinates

Forms in coordinate displays depend on a choice of linear coordinates on the model space. Two
choices have the same compatible charts, so the displays for one choice are displays for the other.
The resulting map of forms keeps the values of a form and is the identity on holomorphic forms.
Hence the isomorphism between Dolbeault classes and the cohomology of the sheaf of holomorphic forms
does not depend on the choice.
-/

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.FormComparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree.Frame
open ComplexGeometry.ANNSComparison TopologicalSpace HolBundle HolBundle.Presentation
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

open CategoryTheory Opposite ANNSComparison.FormSheaf
open ANNS.ChapterIII.Bidegree.WithFrame (includeHol includeHol_pure fromCoordinates)

section GeneralModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n m : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (e' : E ≃L[ℂ] (Fin m → ℂ))

/-- Atlases for two choices of linear coordinates have the same compatible charts. -/
theorem admits_of_admits {a : Chart M} (h : (coordinateAtlas E M e').Admits a) :
    (coordinateAtlas E M e).Admits a := by
  intro x hx
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩ := h x hx
  refine ⟨⟨c₁, ?_⟩, ⟨c₂, ?_⟩⟩
  · have h₀ : AnalyticAt ℂ (e' ∘ e.symm) (e (chartAt E x x)) :=
      (e'.analyticAt _).comp (e.symm.analyticAt _)
    have h₃ := h₁.comp_of_eq h₀ (congrArg e' (e.symm_apply_apply _))
    refine h₃.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    change a.e ((chartAt E x).symm (e'.symm (e' (e.symm z)))) = a.e ((chartAt E x).symm (e.symm z))
    rw [e'.symm_apply_apply]
  · have h₀ : AnalyticAt ℂ (e ∘ e'.symm) (e' (chartAt E x (a.e.symm (a.e x)))) :=
      (e.analyticAt _).comp (e'.symm.analyticAt _)
    have h₃ := h₀.comp_of_eq h₂ rfl
    refine h₃.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    change e (e'.symm (e' (chartAt E x (a.e.symm z)))) = e (chartAt E x (a.e.symm z))
    rw [e'.symm_apply_apply]

/-- Atlases for two choices of linear coordinates have the same holomorphic functions. -/
theorem good_of_good {f : M → H 1} {x : M} (h : (coordinateAtlas E M e').Good f x) :
    (coordinateAtlas E M e).Good f x :=
  Atlas.good_pi.mpr fun i ↦
    (good_iff E M e _ x).mpr ((good_iff E M e' _ x).mp (Atlas.good_pi.mp h i))

/-- A frame of the trivial line bundle, for other linear coordinates. -/
@[expose] def relabelFrame {T : Opens M} (f : (trivialData E M e').Frame T) :
    (trivialData E M e).Frame T where
  basis := f.basis
  sections j := by
    refine ((trivialData E M e).section_iff _).mpr fun x hx ↦ ?_
    have h := ((trivialData E M e').section_iff _).mp (f.sections j) x hx
    exact ProductBundle.good_iff.mpr (good_of_good e e' (ProductBundle.good_iff.mp h))

/-- A display, for other linear coordinates. -/
@[expose] def relabelDisplay (a : (trivialData E M e').Display) : (trivialData E M e).Display where
  chart := a.chart
  admitted := admits_of_admits e e' a.admitted
  T := a.T
  frame := relabelFrame e e' a.frame
  base := a.base
  source := a.source
  valid := a.valid

variable {U : Opens M} {p q : ℕ}

/-- The same form, read in the displays for other linear coordinates. -/
@[expose] def relabel : (trivialData E M e).Form U p q →ₗ[ℂ] (trivialData E M e').Form U p q where
  toFun v := ⟨fun a ↦ v.val ⟨relabelDisplay e e' a.val, a.property⟩,
    fun a b ha hb h ↦ Form.change v (relabelDisplay e e' a) (relabelDisplay e e' b) ha hb h,
    fun a ha i ↦ Form.degree v (relabelDisplay e e' a) ha i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dbar_relabel (v : (trivialData E M e).Form U p q) :
    (trivialData E M e').dbar U p q (relabel e e' v) =
      relabel e e' ((trivialData E M e).dbar U p q v) := rfl

theorem point_relabel (v : (trivialData E M e).Form U p q) (a : (trivialData E M e').Display)
    (x : M) (i : Fin 1) : Form.point (relabel e e' v) a x i =
      Form.point v (relabelDisplay e e' a) x i := rfl

/-- The change of linear coordinates keeps the values of a form. -/
theorem value_relabel (v : (trivialData E M e).Form U p q) {x : M} (hx : x ∈ U) :
    value e' (relabel e e' v) x = value e v x := by
  let a := relabelDisplay e e' (pointDisplay e' x)
  let b := pointDisplay e x
  have ha : x ∈ a.base := mem_pointDisplay e' (mem_chart_source E x)
  have hb : x ∈ b.base := mem_pointDisplay e (mem_chart_source E x)
  have h := Form.point_change v a b ha hb hx 0
  have hc : a.coefficient b 0 0 x = 1 := by
    change ((trivialData E M e).localFrame ()).read x
      (((trivialData E M e).localFrame ()).write x (Pi.single 0 1)) 0 = 1
    rw [((trivialData E M e).localFrame ()).read_write (Set.mem_univ x), Pi.single_eq_same]
  rw [Fin.sum_univ_one, hc, one_smul] at h
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  rw [value, value, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, point_relabel, h]
  refine (realize_pull (n := n) (m := m) (fderiv ℂ (a.coords b) (a.e x)) _ _).symm.trans ?_
  refine congrArg _ (funext fun i ↦ ?_)
  have hd : HasFDerivAt (a.coords b) (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap)
      (a.e x) := by
    refine HasFDerivAt.congr_of_eventuallyEq
      (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).hasFDerivAt ?_
    have ht : a.e x ∈ (a.e).target := a.e.map_source (a.source ha)
    filter_upwards [a.e.open_target.eventually_mem ht] with z hz
    have hz' : e'.symm z ∈ (chartAt E x).target := by
      have h : z ∈ ((chartAt E x).transHomeomorph e'.toHomeomorph).target := hz
      simpa using h
    change e (chartAt E x ((chartAt E x).symm (e'.symm z))) = e (e'.symm z)
    rw [(chartAt E x).right_inv hz']
  rw [hd.fderiv]
  exact congrArg e (e'.symm_apply_apply (w i))

-- The lemmas below are stated for an arbitrary section `y`. Comparing the section of a holomorphic
-- form with its underlying form by `rfl` makes the kernel unfold the sheaf isomorphism without end.
/-- The form underlying a section of the sheaf of closed forms. -/
@[expose] def sectionForm (y : (closedFormSheaf E M e (trivialData E M e) p q).val.obj (op U)) :
    (trivialData E M e).Form U p q :=
  (show closedSubmodule (trivialData E M e) p q U from y).val

/-- The values of a form multiplied by a holomorphic function. -/
theorem value_smul_function (f : HolomorphicFunction E U) (v : (trivialData E M e).Form U p q)
    {x : M} (hx : x ∈ U) :
    value e (show (trivialData E M e).Form U p q from f • (show HolomorphicModule.onOpen
      (smoothFormSheaf E M e (trivialData E M e) p q) U from v)) x = f ⟨x, hx⟩ • value e v x := by
  have h := point_smul ((structureIso E M e).inv.hom.app (op U) f) v (pointDisplay e x)
    (mem_pointDisplay e (mem_chart_source E x)) hx 0
  refine (congrArg (fun w ↦ (realize (n := n) (p + q) w).compContinuousLinearMap
    (e.toContinuousLinearMap.restrictScalars ℝ)) h).trans ?_
  rw [map_smul]
  have hf : ((structureIso E M e).inv.hom.app (op U) f).val ⟨x, hx⟩ = f ⟨x, hx⟩ :=
    holomorphicGerms.extend_apply f hx
  rw [hf]
  rfl

variable (E M p q) in
/-- The change of linear coordinates on the sheaf of smooth forms. -/
@[expose] def relabelSmooth : smoothFormSheaf E M e (trivialData E M e) p q ⟶
    smoothFormSheaf E M e' (trivialData E M e') p q :=
  HolomorphicModule.ofSections _ (fun U ↦
    { toFun := fun v : (trivialData E M e).Form U p q ↦ relabel e e' v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun f v ↦ value_injective e' fun x hx ↦ by
        refine (value_relabel e e' _ hx).trans ((value_smul_function e f v hx).trans ?_)
        refine Eq.trans ?_ (value_smul_function e' f _ hx).symm
        rw [value_relabel e e' v hx] }) fun _ _ ↦ rfl

variable (E M p q) in
/-- The change of linear coordinates on the sheaf of closed forms. -/
@[expose] def relabelClosed : closedFormSheaf E M e (trivialData E M e) p q ⟶
    closedFormSheaf E M e' (trivialData E M e') p q :=
  HolomorphicModule.ofSections _ (fun U ↦
    { toFun := fun v : closedSubmodule (trivialData E M e) p q U ↦
        (⟨relabel e e' v.val, (dbar_relabel e e' v.val).trans
          ((congrArg (relabel e e') v.property).trans (map_zero _))⟩ :
            closedSubmodule (trivialData E M e') p q U)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun f v ↦ Subtype.ext
        (((relabelSmooth E M e e' p q).val.app (op U)).hom.map_smul f v.val) }) fun _ _ ↦ rfl

theorem sectionForm_injective
    {y z : (closedFormSheaf E M e (trivialData E M e) p q).val.obj (op U)}
    (h : sectionForm e y = sectionForm e z) : y = z :=
  Subtype.ext (p := fun v ↦ v ∈ closedSubmodule (trivialData E M e) p q U) h

theorem sectionForm_relabelClosed
    (y : (closedFormSheaf E M e (trivialData E M e) p q).val.obj (op U)) :
    sectionForm e' ((relabelClosed E M e e' p q).val.app (op U) y) =
      relabel e e' (sectionForm e y) := rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- A composite of maps of modules is determined by its values on sections. -/
theorem comp_eq_of_app {A B C : SheafOfModules.{0} (holomorphicStructureSheaf E M)} (f : A ⟶ B)
    (g : B ⟶ C) (h : A ⟶ C) (H : ∀ (U : Opens M) (s : A.val.obj (op U)),
      g.val.app (op U) (f.val.app (op U) s) = h.val.app (op U) s) : f ≫ g = h := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact H (unop V)

theorem map_closedClass (c : ANNS.NonnegativeCohomology.cycles ((trivialData E M e).dbar ⊤ p) q)
    (c' : ANNS.NonnegativeCohomology.cycles ((trivialData E M e').dbar ⊤ p) q)
    (h : relabel e e' c.val = c'.val) :
    moduleCohomologyMap 0 (relabelClosed E M e e' p q)
      (closedClass E M e (trivialData E M e) p q c) =
        closedClass E M e' (trivialData E M e') p q c' := by
  apply (moduleCohomologyZero _).injective
  refine (moduleCohomologyZero_naturality _ _).trans ?_
  refine (congrArg ((relabelClosed E M e e' p q).val.app (op ⊤))
    ((moduleCohomologyZero (closedFormSheaf E M e (trivialData E M e) p q)).apply_symm_apply
      (⟨c.val, c.property⟩ : closedSubmodule (trivialData E M e) p q ⊤))).trans ?_
  refine Eq.trans ?_ ((moduleCohomologyZero (closedFormSheaf E M e' (trivialData E M e') p q)
    ).apply_symm_apply (⟨c'.val, c'.property⟩ : closedSubmodule (trivialData E M e') p q ⊤)).symm
  exact Subtype.ext h
theorem map_closedIterate (y : moduleCohomology (closedFormSheaf E M e (trivialData E M e) p q) 0) :
    moduleCohomologyMap q (relabelClosed E M e e' p 0)
      (closedIterate E M e (trivialData E M e) p q y) =
        closedIterate E M e' (trivialData E M e') p q
          (moduleCohomologyMap 0 (relabelClosed E M e e' p q) y) :=
  moduleIterate_naturality (shortExact E M e (trivialData E M e) p)
    (shortExact E M e' (trivialData E M e') p) (relabelClosed E M e e' p)
    (relabelSmooth E M e e' p) (fun _ ↦ rfl) (fun _ ↦ rfl) q 0 q (Nat.zero_add q) y


end GeneralModel

section HolomorphicForms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n m : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (e' : E ≃L[ℂ] (Fin m → ℂ))

variable {U : Opens M} {p q : ℕ}

omit [FiniteDimensional ℂ E] in
/-- The value of a holomorphic covector of degree `p` on `p` tangent vectors. -/
private theorem evaluate_includeHol (w : ⋀[ℂ]^p (Module.Dual ℂ (H n))) (v : Fin p → E) :
    evaluate (fun i ↦ e (v i))
      (includeHol n p (exteriorPower.map p (covectorPack n).toLinearMap w)) =
        formModelEquiv E e p w v := by
  let L : ⋀[ℂ]^p (Module.Dual ℂ (H n)) →ₗ[ℂ] ℂ := (evaluate fun i ↦ e (v i)) ∘ₗ includeHol n p ∘ₗ
    exteriorPower.map p (covectorPack n).toLinearMap
  let R : ⋀[ℂ]^p (Module.Dual ℂ (H n)) →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦ formModelEquiv E e p w v
      map_add' := fun a b ↦ by rw [map_add]; rfl
      map_smul' := fun a b ↦ by rw [map_smul]; rfl }
  have h : L = R := by
    apply exteriorPower.linearMap_ext
    ext f
    change evaluate (fun i ↦ e (v i)) (includeHol n p (exteriorPower.map p
      (covectorPack n).toLinearMap (exteriorPower.ιMulti ℂ p f))) =
        formModelEquiv E e p (exteriorPower.ιMulti ℂ p f) v
    rw [exteriorPower.map_apply_ιMulti, includeHol_pure, formModelEquiv_ιMulti]
    refine (evaluate_det _ _).trans (congrArg Matrix.det (Matrix.ext fun i j ↦ ?_))
    change evalOne (e (v i)) (ANNS.ChapterIII.Bidegree.letter .hol (covectorPack n (f j))) =
      f j (e (v i))
    have hc : covectorPack n (f j) ⬝ᵥ e (v i) = f j (e (v i)) :=
      Dual.pack_apply (LinearMap.toContinuousLinearMap (f j)) (e (v i))
    exact (ANNS.ChapterIII.Bidegree.Frame.hol _ _).trans hc
  exact LinearMap.congr_fun h w

variable (E M p) in
/-- Holomorphic forms as closed forms. -/
@[expose] def closedFormIso : HolomorphicForm.moduleSheaf E M p ≅
    closedFormSheaf E M e (trivialData E M e) p 0 :=
  coefficientIso E M e (Tangent.omegaEncoding (pure E M e) p _) (scalarFormCoefficients E M e p)

/-- The closed form of a holomorphic form has the same values. -/
theorem value_closedFormIso (s : (HolomorphicForm.moduleSheaf E M p).val.obj (op U)) {x : M}
    (hx : x ∈ U) (v : Fin p → E) :
    value e (sectionForm e ((closedFormIso E M e p).hom.val.app (op U) s)) x v =
      (show HolomorphicForm.sections E p U from s).val ⟨x, hx⟩ v := by
  let κ := (omegaIso E M e p).inv.val.app (op U) s
  let a := pointDisplay e x
  have h₁ := point_omegaTrivial (pure E M e) p κ a (mem_pointDisplay e (mem_chart_source E x)) hx 0
  have h₂ : Form.point (sectionForm e ((closedFormIso E M e p).hom.val.app (op U) s)) a x 0 =
      Tangent.readAt (pure E M e) p a.chart x
        ((Tangent.forms (pure E M e) p).data.predicate.ev κ ⟨x, hx⟩) := h₁
  let w := (Tangent.forms (pure E M e) p).data.predicate.ev κ ⟨x, hx⟩
  have h₃ : formModelEquiv E e p w = s.val ⟨x, hx⟩ := omegaIso_inv_app E M e p U s ⟨x, hx⟩
  have h₄ : Tangent.readAt (pure E M e) p a.chart x w =
      includeHol n p (exteriorPower.map p (covectorPack n).toLinearMap w) := by
    refine (Tangent.readAt_standard (pure E M e) x ((pure E M e).mem x) w).trans ?_
    have h₅ := formCoordinates_read E M e p x x (mem_chart_source E x)
      fun y ↦ open Classical in
        if h : y ∈ U then (Tangent.forms (pure E M e) p).data.predicate.ev κ ⟨y, h⟩ else 0
    rw [HolomorphicForm.inFrame_self, formValue, dite_eq_left hx, ← formCoordinates_pack] at h₅
    have h₆ := (formCoordinates E e p).injective h₅
    refine (congrArg (fromCoordinates n p) h₆).trans ?_
    exact congrArg (includeHol n p) ((Exterior.pack n p).symm_apply_apply _)
  rw [value, h₂]
  refine (realize_apply _ _).trans ?_
  refine (congrArg (evaluate fun i ↦ e (v i)) h₄).trans ?_
  rw [evaluate_includeHol, h₃]

private theorem relabel_closedFormIso (s : (HolomorphicForm.moduleSheaf E M p).val.obj (op U)) :
    relabel e e' (sectionForm e ((closedFormIso E M e p).hom.val.app (op U) s)) =
      sectionForm e' ((closedFormIso E M e' p).hom.val.app (op U) s) :=
  value_injective e' fun _ hx ↦ (value_relabel e e' _ hx).trans
    (ContinuousAlternatingMap.ext fun v ↦ (value_closedFormIso e s hx v).trans
      (value_closedFormIso e' s hx v).symm)

private theorem relabelClosed_closedFormIso (s : (HolomorphicForm.moduleSheaf E M p).val.obj (op U)) :
    (relabelClosed E M e e' p 0).val.app (op U) ((closedFormIso E M e p).hom.val.app (op U) s) =
      (closedFormIso E M e' p).hom.val.app (op U) s :=
  sectionForm_injective e' ((sectionForm_relabelClosed e e' _).trans (relabel_closedFormIso e e' s))

/-- The change of linear coordinates is the identity on holomorphic forms. -/
theorem closedFormIso_relabel :
    (closedFormIso E M e p).hom ≫ relabelClosed E M e e' p 0 = (closedFormIso E M e' p).hom :=
  comp_eq_of_app _ _ _ fun _ s ↦ relabelClosed_closedFormIso e e' s

variable [T2Space M] [CompactSpace M]

/-- The image of a Dolbeault class in the cohomology of closed forms. -/
private theorem map_scalarDolbeaultEquiv
    (c : ANNS.NonnegativeCohomology.cycles ((trivialData E M e).dbar ⊤ p) q) :
    moduleCohomologyMap q (closedFormIso E M e p).hom
      (scalarDolbeaultEquiv E M e p q (ANNS.NonnegativeCohomology.classOf _
        (fun _ v ↦ (trivialData E M e).dbar_square v) q c)) =
      ANNS.ChapterII.ResolutionSign.sign q • closedIterate E M e (trivialData E M e) p q
        (closedClass E M e (trivialData E M e) p q c) :=
  encodedEquiv_classOf E M e (Tangent.omegaEncoding (pure E M e) p _)
    (scalarFormCoefficients E M e p) q c

/-- **Independence of linear coordinates.** A closed form, read in two linear
coordinate systems, has the same class in the cohomology of the sheaf of holomorphic forms. -/
theorem scalarDolbeaultEquiv_relabel
    (c : ANNS.NonnegativeCohomology.cycles ((trivialData E M e).dbar ⊤ p) q)
    (c' : ANNS.NonnegativeCohomology.cycles ((trivialData E M e').dbar ⊤ p) q)
    (h : relabel e e' c.val = c'.val) :
    scalarDolbeaultEquiv E M e p q (ANNS.NonnegativeCohomology.classOf _
      (fun _ v ↦ (trivialData E M e).dbar_square v) q c) =
    scalarDolbeaultEquiv E M e' p q (ANNS.NonnegativeCohomology.classOf _
      (fun _ v ↦ (trivialData E M e').dbar_square v) q c') := by
  apply (moduleCohomologyEquiv q (closedFormIso E M e' p)).injective
  refine Eq.trans ?_ (map_scalarDolbeaultEquiv e' c').symm
  refine (congrArg (fun k ↦ moduleCohomologyMap q k _) (closedFormIso_relabel e e').symm).trans ?_
  refine (moduleCohomologyMap_comp q _ _ _).trans ?_
  rw [map_scalarDolbeaultEquiv, map_zsmul, map_closedIterate, map_closedClass e e' c c' h]

end HolomorphicForms

end ComplexGeometry.FormComparison
