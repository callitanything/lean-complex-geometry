module

public import ComplexGeometryHRR.CovectorEquiv
public import ComplexGeometry.Analysis.Dolbeault.MetricSymbol

@[expose] public section

noncomputable section
namespace IndexInterop

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ANNS.ChapterIII.Bidegree.FiberHodge ANNS.ChapterIII.OneOne
open ComplexGeometry ComplexGeometry.DolCoordinates ComplexGeometry.DolbeaultSymbol
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))

open ANNS.ChapterIII.Wirtinger Complex
open scoped ComplexConjugate Matrix

open ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric

theorem normalizedDual_injective (B : Mat n) (hB : IsUnit B) :
    Function.Injective (normalizedDual B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro L h0
  by_contra hL
  have hn : fderiv ℝ L 0 ≠ 0 := by rw [ContinuousLinearMap.fderiv]; exact hL
  have hp := real_symbol_positive hB L.differentiableAt hn
  change dualSide .anti B L 0 = 0 at h0
  simp [h0] at hp

/-- In each fixed display the inverse is precisely the real metric dual
of the vector in the chosen normal frame, including its normalization. -/
theorem covectorEquiv_inverse (x : X) (G B : Mat n) (e : pull G B = 1)
    (v : Euclidean n) :
    letI := DolbeaultRealAtlas.charted b
    display_covector b P x ((covectorEquiv b P x B (isUnit_of_pull_one e)).symm v) =
      realMatrix G (B *ᵥ (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n) v)) := by
  let := DolbeaultRealAtlas.charted b
  let U := EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)
  let T := covectorEquiv b P x B (isUnit_of_pull_one e)
  apply normalizedDual_injective B (isUnit_of_pull_one e)
  change normalizedDual B (display_covector b P x (T.symm v)) =
    dualSide .anti B (realMatrix G (B *ᵥ U v)) 0
  rw [dualSide_metric_normal G B e]
  apply U.symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact T.apply_symm_apply v


end IndexInterop
