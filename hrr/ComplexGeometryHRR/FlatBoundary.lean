module

public import ComplexGeometryHRR.TwistedBoundary
public import ComplexGeometryHRR.CotangentFlat
public import ComplexGeometryHRR.CoefficientTensor
public import ComplexGeometryHRR.CovectorEquiv

@[expose] public section

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ANNS.ChapterIII.Bidegree.WithFrame.Connection.Radial
open ANNS.ChapterIII.Bidegree.FiberHodge ANNS.ChapterIII.OneOne
open ComplexGeometry ComplexGeometry.DolCoordinates ComplexGeometry.DolbeaultSymbol
open ComplexGeometry.FrechetOperator
open scoped ContDiff Manifold Matrix

attribute [local instance] coreNorm coreNormedSpace isFiniteRank_pullback
  t2Space_cotangent locallyCompactSpace_cotangent t2Space_fiberBundleTotal
  locallyCompactSpace_fiberBundleTotal

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)
  (g : Fundamental.Metric b) (h : P.Metric)
  {ke ko : ℕ}
  (ee : Model ke ≃L[ℂ] DolParityCoordinates.Model n r 0)
  (eo : Model ko ≃L[ℂ] DolParityCoordinates.Model n r 1)

local notation "Ev" => VectorBundleCore.Fiber (productCore b P 0 (fun i : Fin (n+1) ↦ evenDegree i) ee)
local notation "Od" => VectorBundleCore.Fiber (productCore b P 0 (fun i : Fin (n+1) ↦ evenDegree i + 1) eo)
local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "p" => (cotangentProjection (n := n * 2) (M := X) : _ → X)
local notation "K" => cotangentZeroSet (n := n * 2) (M := X)

/-- The punctured covector determined by the real index metric. -/
def flatPunctured (x : X) :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    ∀ v : TangentSpace 𝓘(ℝ, W) x, v ≠ 0 →
      PuncturedCotangentBundle (n := n * 2) (M := X) := by
  letI := DolbeaultRealAtlas.charted b
  letI := DolbeaultRealAtlas.smooth b ∞
  intro v hv
  let G := interleavedMetric b g
  refine ⟨⟨x, G.inner x v⟩, ?_⟩
  change G.inner x v ≠ 0
  intro he
  have ht := G.pos x v hv
  simp [he] at ht

/-- The single boundary in the actual symbol class at the metric dual
of a tangent vector. Any frame normalizing the Hermitian form is allowed. -/
theorem boundary_along_flat :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    letI := modelTopology (Model ke) Ev
    letI := modelTopology (Model ko) Od
    letI := isFiniteRank_model (Model ke) Ev
    letI := isFiniteRank_model (Model ko) Od
    ∃ U : RelativeTriple (p *ᵖ Ev) (p *ᵖ Od) Kᶜ,
      (CompactSupportTriple.mk K isCompact_cotangentZeroSet U).compactSupportClass =
        dolbeault_class b P g h ee eo ∧
      ∀ (x : X) (u : TangentSpace 𝓘(ℝ, W) x) (hu : u ≠ 0)
        (B : Mat n) (e : pull (g.val x) B = 1) (v : Ev x),
          (coefficientColumns n r 1).symm (oddCoordinates b P eo x (g.val x) B e
            (U.linearEquiv (flatPunctured b g x u hu) v)) =
          (cliffordSymbolParity ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm
            (B⁻¹ *ᵥ realToHolomorphic b x u)) 0).lTensor (Fin r → ℂ)
            ((coefficientColumns n r 0).symm (evenCoordinates b P ee x (g.val x) B e v)) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := modelTopology (Model ke) Ev
  let := modelTopology (Model ko) Od
  let := isFiniteRank_model (Model ke) Ev
  let := isFiniteRank_model (Model ko) Od
  obtain ⟨U, hU, hact⟩ := twisted_boundary b P g h ee eo
  refine ⟨U, hU, ?_⟩
  intro x u hu B e v
  have act := hact (flatPunctured b g x u hu)
  dsimp only [flatPunctured] at act
  have he : ((fixedDisplay b P x).baseMetric g).m ((fixedDisplay b P x).e x) =
      g.val x := display_metric_center b g P x
  rw [he] at act
  have hv : covectorEquiv b P x B (isUnit_of_pull_one e)
      ((interleavedMetric b g).inner x u) =
      (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm
        (B⁻¹ *ᵥ realToHolomorphic b x u) :=
    covector_coordinates_flat b g P x B e u
  rw [← hv]
  exact act B e v

end IndexInterop
