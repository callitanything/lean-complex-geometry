module

public import ComplexGeometryHRR.ChartCycle
public import ComplexGeometryHRR.RealToHolomorphic
public import TauCeti.LinearAlgebra.Complex.Determinant
public import AtiyahSinger.Topology.HomologicalOrientation
public import AtiyahSinger.Topology.LocalHomologyChart
public import ComplexGeometry.Analysis.Dolbeault.RealAtlas

@[expose] public section

/-! Fix the translated simplex in the actual interleaved charts. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger Bundle
open ComplexGeometry ComplexGeometry.DolbeaultRealAtlas
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] {n : ℕ} {A : Atlas X} (b : A.Pure n)

local notation "W" => EuclideanSpace ℝ (Fin (n * 2))

theorem positive_real_transition (x i : X) (hi : x ∈ (coord b i).source) :
    ∃ L : W ≃L[ℝ] W, HasFDerivAt (fun v ↦ coord b i ((coord b x).symm v))
      L.toContinuousLinearMap (coord b x x) ∧ 0 < LinearMap.det L.toLinearMap := by
  let := b.charted
  let := b.complex 1
  rw [DolbeaultRealAtlas.source] at hi
  let M := (TangentSpace 𝓘(ℂ, H n) : X → Type)
  let D := (tangentSpaceCastModel 𝓘(ℂ, H n) x).symm.trans
    ((trivializationAt (H n) M i).continuousLinearEquivAt ℂ x hi)
  have hD : D.toContinuousLinearMap = complexTransition b x i x := by
    apply ContinuousLinearMap.ext
    intro v
    change tangentCoordChange 𝓘(ℂ, H n) x i x v = b.velocity x i x v
    rw [b.holomorphic_velocity]
  let f := toComplex n
  let L := (f.trans (D.restrictScalars ℝ)).trans f.symm
  refine ⟨L, ?_, ?_⟩
  · have hd : HasFDerivAt (b.coord i ∘ (b.coord x).symm)
        (D.toContinuousLinearMap.restrictScalars ℝ) (f (coord b x x)) := by
      rw [show f (coord b x x) = b.coord x x from f.apply_symm_apply _, hD]
      exact transition_derivative b x i x (b.mem x) hi
    exact f.symm.hasFDerivAt.comp (coord b x x)
      (hd.comp (coord b x x) f.hasFDerivAt)
  · have hd : LinearMap.det L.toLinearMap =
        LinearMap.det (D.toLinearMap.restrictScalars ℝ) :=
      LinearMap.det_conj (D.toLinearMap.restrictScalars ℝ) f.symm.toLinearEquiv
    rw [hd, LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_pos]
    exact (LinearEquiv.isUnit_det' D.toLinearEquiv).ne_zero

variable [T2Space X]

/-- Determine a homological orientation by the actual chain convention.
There is no comparison with a different normalization in this definition. -/
theorem unique_interleaved_orientation :
    letI := DolbeaultRealAtlas.charted b
    ∃! O : HomologicalOrientation (n * 2) X,
      ∀ (i x : X) (hx : x ∈ (coord b i).source),
        localHomologyChartEquiv (coord b i) x hx (n * 2) (O.localGenerator x 1) =
          euclideanLocalOrientationCycle (n * 2) (coord b i x) := by
  let := DolbeaultRealAtlas.charted b
  exact existsUnique_chart_positivity (m := n * 2) (positive_real_transition b)

def interleavedOrientation : HomologicalOrientation (n * 2) X :=
  (unique_interleaved_orientation b).exists.choose

theorem interleaved_orientation_chart (i x : X) (hx : x ∈ (coord b i).source) :
    localHomologyChartEquiv (coord b i) x hx (n * 2)
      ((interleavedOrientation b).localGenerator x 1) =
        euclideanLocalOrientationCycle (n * 2) (coord b i x) :=
  (unique_interleaved_orientation b).exists.choose_spec i x hx

end IndexInterop
