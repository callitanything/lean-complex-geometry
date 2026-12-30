module

public import ComplexGeometryHRR.DolbeaultBoundary
public import ComplexGeometryHRR.ExteriorColumns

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
open scoped ContDiff Manifold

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

/-- One even and one odd coordinate map work for every nonzero covector at a point. -/
def evenCoordinates (x : X) (G B : Mat n) (e : pull G B = 1) :
    Ev x ≃ₗ[ℂ] (Fin r → exteriorPart n 0) :=
  (ee.toLinearEquiv.trans
    (DolParityCoordinates.normalParityCoordinates (by decide : 0 < 2) G B e)).trans
      (exteriorColumns n r 0).symm

def oddCoordinates (x : X) (G B : Mat n) (e : pull G B = 1) :
    Od x ≃ₗ[ℂ] (Fin r → exteriorPart n 1) :=
  (eo.toLinearEquiv.trans
    (DolParityCoordinates.normalParityCoordinates (by decide : 1 < 2) G B e)).trans
      (exteriorColumns n r 1).symm

omit [T2Space X] [CompactSpace X] in
/-- Read the external Clifford symbol on each coefficient column. -/
theorem read_clifford (x : X) (φ : X → ℝ) (v : Ev x) (w : Od x)
    (hw : exterior_action b P g ee eo x φ v w) :
    let a := fixedDisplay b P x
    let G := (a.baseMetric g).m (a.e x)
    ∀ (B : Mat n) (e : pull G B = 1),
      let u := (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm
        (dualSide .anti B (φ ∘ a.e.symm) (a.e x))
      oddCoordinates b P eo x G B e w =
        fun j ↦ cliffordSymbolParity u 0 (evenCoordinates b P ee x G B e v j) := by
  intro a G B e u
  have hr := read_exteriorColumns (n := n) (r := r) 0 u
    (DolParityCoordinates.normalParityCoordinates (by decide : 0 < 2) G B e (ee v))
    (DolParityCoordinates.normalParityCoordinates (by decide : 1 < 2) G B e (eo w))
  apply hr
  dsimp only [u]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hw B e

/-- The zero-section control, class and the single boundary map are simultaneous. -/
theorem dolbeault_boundary_clifford :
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
      ∀ z : PuncturedCotangentBundle (n := n * 2) (M := X),
        ∃ φ : X → ℝ, ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℝ) ∞ φ ∧ φ z.val.proj = 0 ∧
          mfderiv 𝓘(ℝ, W) 𝓘(ℝ, ℝ) φ z.val.proj = z.val.snd ∧
          let a := fixedDisplay b P z.val.proj
          let G := (a.baseMetric g).m (a.e z.val.proj)
          ∀ (B : Mat n) (e : pull G B = 1),
            let u := (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm
              (dualSide .anti B (φ ∘ a.e.symm) (a.e z.val.proj))
            ∀ v : Ev z.val.proj,
              oddCoordinates b P eo z.val.proj G B e (U.linearEquiv z v) =
                fun j ↦ cliffordSymbolParity u 0 (evenCoordinates b P ee z.val.proj G B e v j) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := modelTopology (Model ke) Ev
  let := modelTopology (Model ko) Od
  let := isFiniteRank_model (Model ke) Ev
  let := isFiniteRank_model (Model ko) Od
  obtain ⟨U, hU, hu⟩ := dolbeault_boundary b P g h ee eo
  refine ⟨U, hU, fun z ↦ ?_⟩
  obtain ⟨φ, hφ, hz, hd, ha⟩ := hu z
  refine ⟨φ, hφ, hz, hd, ?_⟩
  intro a G B e u v
  exact read_clifford b P g ee eo z.val.proj φ v _ (ha v) B e


end IndexInterop
