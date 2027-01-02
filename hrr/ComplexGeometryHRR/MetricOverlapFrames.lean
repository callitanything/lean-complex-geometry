module

public import ComplexGeometryHRR.MetricDisplayBundleFormula
public import ComplexGeometry.Analysis.Dolbeault.ColumnTransition

@[expose] public section

/-! Coordinates of actual coefficient vectors on overlapping displays. -/
noncomputable section
namespace IndexInterop
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open ComplexGeometry.DolParityTransition Matrix
open scoped Matrix

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n)

theorem fixedDisplay_frame_read (i x : X) (hx : x ∈ (fixedDisplay b P i).base) (v : V x) :
    (fixedDisplay b P i).frame.read x v = P.frameEquiv (P.cover i).choose x hx.2 v := by
  have hh : x ∈ P.U (P.cover i).choose := hx.2
  simp [fixedDisplay, Presentation.display, Presentation.localFrame, Presentation.Frame.read, hh]

theorem fixedDisplay_coefficient_read (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base) (v : V x) :
    P.frameEquiv (P.cover i).choose x hi.2 v =
      displayCoefficientMatrix (fixedDisplay b P i) (fixedDisplay b P j) x *ᵥ
        P.frameEquiv (P.cover j).choose x hj.2 v := by
  rw [← fixedDisplay_frame_read b i x hi v, ← fixedDisplay_frame_read b j x hj v]
  funext k
  exact ((fixedDisplay b P i).coefficient_formula (fixedDisplay b P j) hj v k)
