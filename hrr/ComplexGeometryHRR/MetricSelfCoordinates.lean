module

public import ComplexGeometryHRR.MetricNormalClifford
public import ComplexGeometry.Analysis.Dolbeault.ParityCoordinates

@[expose] public section

/-! At the center of its chosen display, the product core reads its
fiber in the original model coordinates. -/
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
theorem localTriv_center (x : X) (w : (productCore b P 0 (degree δ.val) e).Fiber x) :
    ((productCore b P 0 (degree δ.val) e).localTriv x).linearEquivAt ℂ x
      (fixedDisplay_mem b P x) w = w := by
  let C := productCore b P 0 (degree δ.val) e
  let d := C.localTriv x
  have hx : x ∈ d.baseSet := fixedDisplay_mem b P x
  have he := congrFun (d.coe_linearMapAt_of_mem (R := ℂ) hx) w
  rw [d.linearMapAt_def_of_mem hx] at he
  change (d.linearEquivAt ℂ x hx) w = modelTransition b P 0 (degree δ.val) e x x x w at he
  rw [he, modelTransition_self b P 0 (degree δ.val) e x x (fixedDisplay_mem b P x)]
