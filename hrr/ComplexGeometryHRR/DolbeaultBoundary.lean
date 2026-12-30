module

public import ComplexGeometryHRR.DolbeaultBase
public import ComplexGeometryHRR.SymbolPhase
public import ComplexGeometryHRR.NormalAction

@[expose] public section

noncomputable section
namespace IndexInterop

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ComplexGeometry ComplexGeometry.DolCoordinates ComplexGeometry.FrechetOperator
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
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

/-- One continuous boundary on the punctured cotangent bundle. It represents
the original symbol class and has the normal-coordinate exterior action. -/
theorem dolbeault_boundary :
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
          ∀ v : Ev z.val.proj, exterior_action b P g ee eo z.val.proj φ v
            (U.linearEquiv z v) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := IndexInterop.SectionModel.externalBundle b P 0 _ ee
  let := IndexInterop.SectionModel.externalBundle b P 0 _ eo
  let := modelTopology (Model ke) Ev
  let := modelTopology (Model ko) Od
  let := isFiniteRank_model (Model ke) Ev
  let := isFiniteRank_model (Model ko) Od
  let D := differential b P g h 0 ee eo
  have hi := dolbeault_elliptic b P g h ee eo
  refine ⟨commutator_boundary D hi, commutator_boundary_class D hi, fun z ↦ ?_⟩
  obtain ⟨φ, hφ, hz, hd, he⟩ :=
    dolbeault_exterior_action b P g h ee eo z.val.proj z.val.snd z.property
  refine ⟨φ, hφ, hz, hd, fun v ↦ ?_⟩
  rw [commutator_boundary_apply D hi z v]
  exact he v


end IndexInterop
