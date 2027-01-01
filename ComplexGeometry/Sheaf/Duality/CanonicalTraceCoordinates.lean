module

public import ComplexGeometry.Sheaf.Duality.Trace
import ComplexGeometry.Sheaf.Duality.Evaluation
import ComplexGeometry.Sheaf.Duality.IntegralIndependence
import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Canonical
import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Independence

/-!
# Coordinate change for the canonical-line trace

The trace on the canonical line transforms by the determinant of the linear coordinate change.
-/

public noncomputable section

open TopologicalSpace IsManifold CategoryTheory Opposite Set
open scoped ContDiff Manifold
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.Bidegree.WithFrame
open HolBundle HolBundle.Presentation RankDescent
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FormComparison
open HolomorphicModule ComplexGeometry.SerreDuality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ComplexGeometry.SerreDuality

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

private theorem point_canonicalReading_general {U : Opens M}
    (κ : ((canonicalLine E M).restrict U).sections) (p : M) {x : M}
    (hx : x ∈ (pointDisplay e p).base) (hu : x ∈ U) :
    Form.point (sectionForm e ((canonicalReading E M e).hom.val.app (op U) κ))
      (pointDisplay e p) x 0 =
      fromCoordinates n n (fun _ ↦ ((canonicalLine E M).restrict U).coeff κ.val p ⟨x, hu⟩) := by
  let b := ANNSComparison.pure E M e
  let C := omegaMatch E M e
  let η : (Tangent.omega b n).val.obj (op U) := (canonicalIso E M e).inv.val.app (op U) κ
  have hη : C.asLine U η = κ := (matchIso_hom_app C U η).symm.trans
    (congrArg (fun k : changeBase E M e (canonicalLine E M).moduleSheaf ⟶
      changeBase E M e (canonicalLine E M).moduleSheaf ↦ (k.val.app (op U)).hom κ)
        (canonicalIso E M e).inv_hom_id)
  have hv : C.value ((Tangent.forms b n).data.predicate.ev η) = κ.val := congrArg Subtype.val hη
  refine (FormSheaf.point_omegaTrivial b n η (pointDisplay e p) hx hu 0).trans ?_
  refine (Tangent.readAt_standard b p ((pointDisplay e p).source hx) _).trans ?_
  apply congrArg (fromCoordinates n n)
  funext i
  rw [C.uniq i]
  have hc := C.chart_value ((Tangent.forms b n).data.predicate.ev η) p ⟨x, hu⟩
    (mem_source_of_mem e hx)
  exact hc.trans (congrArg (fun f ↦ ((canonicalLine E M).restrict U).coeff f p ⟨x, hu⟩) hv)

open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame
open ANNS.ChapterIII.Bidegree.FiberHodge

variable (e' : E ≃L[ℂ] (Fin n → ℂ))

private theorem relabel_canonicalReading_point {U : Opens M}
    (κ : ((canonicalLine E M).restrict U).sections) {x : M} (hx : x ∈ U) :
    Form.point (relabel e e' (sectionForm e ((canonicalReading E M e).hom.val.app (op U) κ)))
        (pointDisplay e' x) x 0 =
      LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap •
        Form.point (sectionForm e' ((canonicalReading E M e').hom.val.app (op U) κ))
          (pointDisplay e' x) x 0 := by
  let v := sectionForm e ((canonicalReading E M e).hom.val.app (op U) κ)
  let w := sectionForm e' ((canonicalReading E M e').hom.val.app (op U) κ)
  let a := relabelDisplay e e' (pointDisplay e' x)
  let b := pointDisplay e x
  have ha : x ∈ a.base := mem_pointDisplay e' (mem_chart_source E x)
  have hb : x ∈ b.base := mem_pointDisplay e (mem_chart_source E x)
  have hc : a.coefficient b 0 0 x = 1 := by
    change ((trivialData E M e).localFrame ()).read x
      (((trivialData E M e).localFrame ()).write x (Pi.single 0 1)) 0 = 1
    rw [((trivialData E M e).localFrame ()).read_write (Set.mem_univ x), Pi.single_eq_same]
  have hword : Form.point v b x 0 = Form.point w (pointDisplay e' x) x 0 := by
    rw [point_canonicalReading_general E M e κ x hb hx,
      point_canonicalReading_general E M e' κ x ha hx]
  have h := Form.point_change v a b ha hb hx 0
  rw [Fin.sum_univ_one, hc, one_smul, hword] at h
  have htype : ofType n 0 (Form.point w (pointDisplay e' x) x 0) :=
    Form.point_degree w (pointDisplay e' x) ha hx 0
  rw [top_pull _ htype] at h
  have hd : HasFDerivAt (a.coords b) (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap)
      (a.e x) := by
    refine HasFDerivAt.congr_of_eventuallyEq
      (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).hasFDerivAt ?_
    have ht : a.e x ∈ (a.e).target := a.e.map_source (a.source ha)
    filter_upwards [a.e.open_target.eventually_mem ht] with z hz
    have hz' : e'.symm z ∈ (chartAt E x).target := by
      have hh : z ∈ ((chartAt E x).transHomeomorph e'.toHomeomorph).target := hz
      simpa using hh
    change e (chartAt E x ((chartAt E x).symm (e'.symm z))) = e (e'.symm z)
    rw [(chartAt E x).right_inv hz']
  rw [Jacobian.det_hol, hd.fderiv] at h
  exact (point_relabel e e' v (pointDisplay e' x) x 0).trans h

private theorem relabel_canonicalReading_form {U : Opens M}
    (κ : ((canonicalLine E M).restrict U).sections) :
    relabel e e' (sectionForm e ((canonicalReading E M e).hom.val.app (op U) κ)) =
      LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap •
        sectionForm e' ((canonicalReading E M e').hom.val.app (op U) κ) := by
  apply value_injective e'
  intro x hx
  rw [value_smul]
  unfold value
  rw [relabel_canonicalReading_point E M e e' κ hx]
  simp only [map_smul]
  ext t
  rfl

private theorem canonicalReading_relabel :
    (canonicalReading E M e).hom ≫ relabelClosed E M e e' n 0 =
      scalarEnd (canonicalLine E M).moduleSheaf
        (LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap) ≫
        (canonicalReading E M e').hom := by
  apply comp_eq_of_app
  intro U κ
  apply sectionForm_injective e'
  rw [sectionForm_relabelClosed, relabel_canonicalReading_form E M e e' κ]
  change _ = sectionForm e' ((canonicalReading E M e').hom.val.app (op U)
    ((scalarEnd (canonicalLine E M).moduleSheaf
      (LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap)).val.app
        (op U) κ))
  rw [scalarEnd_app, map_smul]
  apply value_injective e'
  intro x hx
  rw [value_smul]
  let f : HolomorphicFunction E U := ⟨fun _ ↦
    LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap,
    contMDiff_const⟩
  change _ = value e'
    (show (trivialData E M e').Form U n 0 from f • (show onOpen
      (FormSheaf.smoothFormSheaf E M e' (trivialData E M e') n 0) U from
      sectionForm e' ((canonicalReading E M e').hom.val.app (op U) κ))) x
  exact (value_smul_function e' f _ hx).symm

open ComplexGeometry.ANNSComparison.FormSheaf
open ANNS.NonnegativeCohomology
variable [T2Space M] [CompactSpace M]

private theorem canonicalDolbeaultEquiv_relabel {q : ℕ}
    (c : cycles ((trivialData E M e).dbar ⊤ n) q)
    (c' : cycles ((trivialData E M e').dbar ⊤ n) q)
    (hc : relabel e e' c.val = c'.val) :
    canonicalDolbeaultEquiv E M e' q
      (classOf _ (fun _ v ↦ (trivialData E M e').dbar_square v) q c') =
      LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap •
        canonicalDolbeaultEquiv E M e q
          (classOf _ (fun _ v ↦ (trivialData E M e).dbar_square v) q c) := by
  let D : ℂ := LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap
  let z := canonicalDolbeaultEquiv E M e q
    (classOf _ (fun _ v ↦ (trivialData E M e).dbar_square v) q c)
  have he : moduleCohomologyMap q (canonicalReading E M e).hom z =
      ANNS.ChapterII.ResolutionSign.sign q • closedIterate E M e (trivialData E M e) n q
        (closedClass E M e (trivialData E M e) n q c) :=
    encodedEquiv_classOf E M e (Tangent.omegaEncoding (pure E M e) n (Line.trivial _))
      (canonicalFormCoefficients E M e) q c
  have he' : moduleCohomologyMap q (canonicalReading E M e').hom
      (canonicalDolbeaultEquiv E M e' q
        (classOf _ (fun _ v ↦ (trivialData E M e').dbar_square v) q c')) =
      ANNS.ChapterII.ResolutionSign.sign q • closedIterate E M e' (trivialData E M e') n q
        (closedClass E M e' (trivialData E M e') n q c') :=
    encodedEquiv_classOf E M e' (Tangent.omegaEncoding (pure E M e') n (Line.trivial _))
      (canonicalFormCoefficients E M e') q c'
  have hm := congrArg (fun f ↦ moduleCohomologyMap q f z) (canonicalReading_relabel E M e e')
  rw [moduleCohomologyMap_comp, moduleCohomologyMap_comp] at hm
  change moduleCohomologyMap q (relabelClosed E M e e' n 0)
      (moduleCohomologyMap q (canonicalReading E M e).hom z) =
    moduleCohomologyMap q (canonicalReading E M e').hom (D • z) at hm
  rw [he, map_zsmul, map_closedIterate, map_closedClass e e' c c' hc, map_smul] at hm
  apply (moduleCohomologyEquiv q (canonicalReading E M e')).injective
  change moduleCohomologyMap q (canonicalReading E M e').hom _ =
    moduleCohomologyMap q (canonicalReading E M e').hom (D • z)
  rw [he', map_smul]
  exact hm


private def relabelTopCycle (v : closedDolbeaultForms (trivialData E M e) n n) :
    closedDolbeaultForms (trivialData E M e') n n :=
  ⟨relabel e e' v.val, by
    change (trivialData E M e').dbar ⊤ n n (relabel e e' v.val) = 0
    rw [dbar_relabel]
    have hv : (trivialData E M e).dbar ⊤ n n v.val = 0 := v.property
    rw [hv, map_zero]⟩

private theorem trace_relabel_class_general (v : closedDolbeaultForms (trivialData E M e) n n)
    (g : Fundamental.Metric (pure E M e)) (g' : Fundamental.Metric (pure E M e')) :
    dolbeaultTrace g' (dolbeaultClass (relabelTopCycle E M e e' v)) =
      dolbeaultTrace g (dolbeaultClass v) := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  exact scalarIntegral_relabel e e' v.val g g'

/-- On a compact Hausdorff complex manifold, changing the linear model coordinates changes the
canonical-line trace by the determinant of the coordinate transition. The model may be in an
arbitrary universe. The manifold lies in `Type` for the atlas and sheaf-cohomology constructions. -/
theorem canonicalTrace_change (x : (canonicalLine E M).cohomology n) :
    LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap *
      canonicalTrace E M e' x = canonicalTrace E M e x := by
  let g := Tangent.Hermitian.choose (pure E M e)
  let g' := Tangent.Hermitian.choose (pure E M e')
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ ((canonicalDolbeaultEquiv E M e n).symm x)
  have hx : canonicalDolbeaultEquiv E M e n (dolbeaultClass c) = x := by
    change canonicalDolbeaultEquiv E M e n (Submodule.Quotient.mk c) = x
    rw [hc]
    exact (canonicalDolbeaultEquiv E M e n).apply_symm_apply x
  let c' := relabelTopCycle E M e e' c
  have hd := canonicalDolbeaultEquiv_relabel E M e e' c c' rfl
  change canonicalDolbeaultEquiv E M e' n (dolbeaultClass c') =
    LinearMap.det (e.toContinuousLinearMap ∘L e'.symm.toContinuousLinearMap).toLinearMap •
      canonicalDolbeaultEquiv E M e n (dolbeaultClass c) at hd
  rw [hx] at hd
  have he := canonicalTrace_dolbeault E M e g (dolbeaultClass c)
  rw [hx] at he
  have he' := canonicalTrace_dolbeault E M e' g' (dolbeaultClass c')
  rw [hd, map_smul, smul_eq_mul] at he'
  exact he'.trans ((trace_relabel_class_general E M e e' c g g').trans he.symm)

end ComplexGeometry.SerreDuality
