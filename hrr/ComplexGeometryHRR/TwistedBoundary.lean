module

public import ComplexGeometryHRR.ReadClifford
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

/-- One and the same relative triple in the symbol class has the twisted
Clifford action for all nonzero covectors in any normal frame at the point. -/
theorem twisted_boundary :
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
        let a := fixedDisplay b P z.val.proj
        let G := (a.baseMetric g).m (a.e z.val.proj)
        ∀ (B : Mat n) (e : pull G B = 1) (v : Ev z.val.proj),
          (coefficientColumns n r 1).symm (oddCoordinates b P eo z.val.proj G B e
            (U.linearEquiv z v)) =
          (cliffordSymbolParity (covectorEquiv b P z.val.proj B
            (isUnit_of_pull_one e) z.val.snd) 0).lTensor (Fin r → ℂ)
            ((coefficientColumns n r 0).symm (evenCoordinates b P ee z.val.proj G B e v)) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := modelTopology (Model ke) Ev
  let := modelTopology (Model ko) Od
  let := isFiniteRank_model (Model ke) Ev
  let := isFiniteRank_model (Model ko) Od
  obtain ⟨U, hU, hu⟩ := dolbeault_boundary_clifford b P g h ee eo
  refine ⟨U, hU, fun z ↦ ?_⟩
  obtain ⟨φ, hφ, _, hd, ha⟩ := hu z
  intro a G B e v
  have hi := covectorCoordinates_jet b P z.val.proj B φ hφ (by rw [hd]; exact z.property)
  rw [hd] at hi
  rw [ha B e v]
  erw [← hi]
  exact coefficientTensor_map 0 (covectorCoordinates b P z.val.proj B z.val.snd)
    (evenCoordinates b P ee z.val.proj G B e v)


end IndexInterop
