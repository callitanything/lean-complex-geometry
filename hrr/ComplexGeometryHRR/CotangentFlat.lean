module

public import ComplexGeometryHRR.InterleavedMetric
public import ComplexGeometryHRR.CovectorMetric
public import ComplexGeometryHRR.AntiOverlap
import ComplexGeometry.Analysis.Dolbeault.MetricSymbol

@[expose] public section

/-! Compute the dual appearing in the global index formula with the same
metric and the same atlas as the Dolbeault principal symbol. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger ComplexGeometry ComplexGeometry.DolbeaultRealAtlas
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ComplexGeometry.DolCoordinates ComplexGeometry.DolbeaultSymbol
open ANNS.ChapterIII.Wirtinger Manifold Complex
open scoped ContDiff Manifold Topology Matrix

variable {X : Type} [TopologicalSpace X] {n : ℕ} {A : Atlas X} (b : A.Pure n)
  (g : Fundamental.Metric b)

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))

theorem antiholomorphicPart_real_matrix (G : Mat n) (u v : H n) :
    antiholomorphicPart (realMatrix G u) v = OneOne.h G u v := by
  have hv : OneOne.g G u (I • v) = 2 * (OneOne.h G u v).im := by
    rw [g_eq, h_right]
    simp
  change ((OneOne.g G u v : ℂ) + I * (OneOne.g G u (I • v) : ℂ)) / 2 = _
  rw [hv, g_eq]
  apply Complex.ext <;> simp

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
theorem cotangent_in_center (x : X) :
    letI := DolbeaultRealAtlas.charted b
    ∀ (ξ : TangentSpace 𝓘(ℝ, W) x →L[ℝ] ℝ) (u : W),
      cotangentInChart b x x ξ (toComplex n u) =
        ξ ((tangentSpaceCastModel 𝓘(ℝ, W) x).symm u) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  intro ξ u
  let φ := extChartAt 𝓘(ℝ, W) x
  have hd : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, W) φ ((b.coord x).symm (b.coord x x)) := by
    rw [(b.coord x).left_inv (b.mem x)]
    exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, W)) (n := ∞)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (I := 𝓘(ℝ, H n)) (I' := 𝓘(ℝ, W)) (I'' := 𝓘(ℝ, W))
    (b.coord x x) hd ((chart_inverse_smooth b x x (b.mem x)).mdifferentiableAt (by simp))
  erw [(b.coord x).left_inv (b.mem x)] at hc
  have he : φ ∘ (b.coord x).symm =ᶠ[𝓝 (b.coord x x)] (toComplex n).symm := by
    filter_upwards [(b.coord x).open_target.eventually_mem ((b.coord x).map_source (b.mem x))]
      with w hw
    change (toComplex n).symm (b.coord x ((b.coord x).symm w)) = _
    rw [(b.coord x).right_inv hw]
  have hp : mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) φ x = ContinuousLinearMap.id ℝ W :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ, W)) (x := x)
  erw [hp] at hc
  change mfderiv 𝓘(ℝ, H n) 𝓘(ℝ, W) (φ ∘ (b.coord x).symm) (b.coord x x) =
    mfderiv 𝓘(ℝ, H n) 𝓘(ℝ, W) (b.coord x).symm (b.coord x x) at hc
  rw [mfderiv_eq_fderiv, he.fderiv_eq,
    (toComplex n).symm.hasFDerivAt.fderiv] at hc
  change ξ (mfderiv 𝓘(ℝ, H n) 𝓘(ℝ, W) (b.coord x).symm (b.coord x x) (toComplex n u)) = _
  erw [← hc]
  exact congrArg ξ ((toComplex n).symm_apply_apply u)

theorem cotangent_flat (x : X) :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    ∀ v : TangentSpace 𝓘(ℝ, W) x,
      cotangentInChart b x x ((interleavedMetric b g).inner x v) =
        realMatrix (g.val x) (realToHolomorphic b x v) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  intro v
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨w, rfl⟩ := (toComplex n).surjective u
  rw [cotangent_in_center]
  rfl

theorem flat_in_chart [T2Space X] [CompactSpace X] (i x : X) (hi : x ∈ (b.coord i).source) :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    ∀ (v : TangentSpace 𝓘(ℝ, W) x) (w : H n),
      antiholomorphicPart (cotangentInChart b i x ((interleavedMetric b g).inner x v))
        (complexTransition b x i x w) = OneOne.h (g.val x) (realToHolomorphic b x v) w := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  intro v w
  rw [← antiholomorphicPart_overlap b x i x (b.mem x) hi, cotangent_flat,
    antiholomorphicPart_real_matrix]

variable {r : ℕ} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)] (P : HolBundle.Presentation A V r)

theorem display_metric_center (x : X) :
    let a := fixedDisplay b P x
    (a.baseMetric g).m (a.e x) = g.val x := by
  intro a
  change baseEntries g (b.coord x) (b.coord x x) = _
  rw [baseEntries_eq, b.matrix_self]

theorem covector_coordinates_flat (x : X) (B : Mat n) (e : pull (g.val x) B = 1) :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    ∀ v : TangentSpace 𝓘(ℝ, W) x,
      covectorCoordinates b P x B ((interleavedMetric b g).inner x v) =
        (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm
          (B⁻¹ *ᵥ realToHolomorphic b x v) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  intro v
  apply (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change dualSide .anti B (cotangentInChart b x x ((interleavedMetric b g).inner x v)) 0 = _
  rw [cotangent_flat]
  have hB := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_pull_one e)
  have he := dualSide_metric_normal _ _ e (B⁻¹ *ᵥ realToHolomorphic b x v) 0
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec] at he
  exact he

end IndexInterop
