module

public import ComplexGeometryHRR.NormalAction
public import ComplexGeometry.Analysis.Dolbeault.ChartSmooth
public import ComplexGeometry.Analysis.Dolbeault.FixedDisplay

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

variable {X : Type} [TopologicalSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))

theorem display_inverse_smooth (x : X) :
    letI := DolbeaultRealAtlas.charted b
    let a := fixedDisplay b P x
    ContMDiffAt 𝓘(ℝ, H a.dim) 𝓘(ℝ, W) ∞ a.e.symm (a.e x) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  intro a
  have hx := a.source (fixedDisplay_mem b P x)
  have hm := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, W)) (n := ∞) (chart_mem_atlas W x)
  have hc := contMDiffAt_of_mem_maximalAtlas hm (mem_chart_source W x)
  rw [contMDiffAt_iff_target]
  refine ⟨a.e.symm.continuousAt (a.e.map_source hx), ?_⟩
  rw [a.e.left_inv hx, contMDiffAt_iff_contDiffAt]
  exact (DolbeaultRealAtlas.contMDiffAt_iff_chart b a.admitted hx).mp hc

/-- The pullback of a cotangent vector by the inverse complex chart. -/
def display_covector (x : X) :
    letI := DolbeaultRealAtlas.charted b
    (TangentSpace 𝓘(ℝ, W) x →L[ℝ] ℝ) →ₗ[ℝ] (H n →L[ℝ] ℝ) := by
  letI := DolbeaultRealAtlas.charted b
  let a := fixedDisplay b P x
  let L := mfderiv 𝓘(ℝ, H a.dim) 𝓘(ℝ, W) a.e.symm (a.e x)
  exact { toFun := fun ξ ↦ ξ.comp L
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }

theorem display_covector_jet (x : X) :
    letI := DolbeaultRealAtlas.charted b
    ∀ (φ : X → ℝ), ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℝ) ∞ φ →
      fderiv ℝ (φ ∘ (fixedDisplay b P x).e.symm) ((fixedDisplay b P x).e x) =
        display_covector b P x (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, ℝ) φ x) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  intro φ hφ
  let a := fixedDisplay b P x
  have hc := mfderiv_comp (I := 𝓘(ℝ, H a.dim)) (I' := 𝓘(ℝ, W)) (I'' := 𝓘(ℝ, ℝ)) (a.e x) (hφ.contMDiffAt.mdifferentiableAt (by simp))
    ((display_inverse_smooth b P x).mdifferentiableAt (by simp))
  erw [a.e.left_inv (a.source (fixedDisplay_mem b P x))] at hc
  rw [mfderiv_eq_fderiv] at hc
  exact hc


end IndexInterop
