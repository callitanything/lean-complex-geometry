module

public import ComplexGeometryHRR.MetricPureOverlap
public import ComplexGeometry.Analysis.Dolbeault.ParityCoordinates

@[expose] public section

/-! Coordinate changes in the actual Dolbeault product fiber. -/
noncomputable section
namespace IndexInterop
open Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates ComplexGeometry.DolParityCoordinates
open scoped Bundle Manifold

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] {P : HolBundle.Presentation A V r}
  (b : A.Pure n) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (δ : ZMod 2) (e : F ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r δ.val)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem displayDolbeault_coordinate_change (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base)
    (w : (productCore b P 0 (degree δ.val) e).Fiber x) :
    e (((productCore b P 0 (degree δ.val) e).localTriv i).linearEquivAt ℂ x hi w) =
      productTransition b P 0 (degree δ.val) i j x
        (e (((productCore b P 0 (degree δ.val) e).localTriv j).linearEquivAt ℂ x hj w)) := by
  let C := productCore b P 0 (degree δ.val) e
  have hcoord (k : X) (hk : x ∈ (fixedDisplay b P k).base) :
      (C.localTriv k).linearEquivAt ℂ x hk w = modelTransition b P 0 (degree δ.val) e x k x w := by
    let t := C.localTriv k
    have hh : x ∈ t.baseSet := hk
    have he := congrFun (t.coe_linearMapAt_of_mem (R := ℂ) hh) w
    rw [t.linearMapAt_def_of_mem hh] at he
    exact he
  rw [hcoord i hi, hcoord j hj]
  change e (modelTransition b P 0 (degree δ.val) e x i x w) =
    productTransition b P 0 (degree δ.val) i j x (e (modelTransition b P 0 (degree δ.val) e x j x w))
  simp only [modelTransition, ContinuousLinearMap.comp_apply]
  erw [e.apply_symm_apply, e.apply_symm_apply]
  change productTransition b P 0 (degree δ.val) i x x (e w) =
    productTransition b P 0 (degree δ.val) i j x (productTransition b P 0 (degree δ.val) j x x (e w))
  exact (productTransition_comp b P 0 (degree δ.val) i j x x hi hj (fixedDisplay_mem b P x) (e w)).symm
