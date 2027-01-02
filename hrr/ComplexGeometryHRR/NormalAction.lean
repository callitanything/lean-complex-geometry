module

public import ComplexGeometryHRR.DolElliptic
import ComplexGeometry.Analysis.Dolbeault.ParitySymbol
public import ComplexGeometry.Analysis.Dolbeault.FirstJet
public import ComplexGeometry.Analysis.Dolbeault.ParityCoordinates

@[expose] public section

noncomputable section
namespace IndexInterop

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ANNS.ChapterIII.Bidegree.WithFrame.Connection.Radial
open ANNS.ChapterIII.Bidegree.FiberHodge ANNS.ChapterIII.OneOne
open ComplexGeometry ComplexGeometry.DolCoordinates ComplexGeometry.FrechetOperator
open scoped ContDiff Manifold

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

/-- Values in the original two fibers, tested in every normal frame of the fixed display. -/
def exterior_action (x : X) (φ : X → ℝ) (v : Ev x) (w : Od x) : Prop :=
  let a := fixedDisplay b P x
  let G := (a.baseMetric g).m (a.e x)
  ∀ (B : Mat n) (e : pull G B = 1),
    (DolParityCoordinates.normalParityCoordinates (by decide : 1 < 2) G B e (eo w)).val =
      DolbeaultSymbol.parityOperator (dualSide .anti B (φ ∘ a.e.symm) (a.e x))
        (DolParityCoordinates.normalParityCoordinates (by decide : 0 < 2) G B e (ee v)).val

theorem dolbeault_exterior_action (x : X) :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    letI := IndexInterop.SectionModel.externalBundle b P 0 _ ee
    letI := IndexInterop.SectionModel.externalBundle b P 0 _ eo
    ∀ ξ : TangentSpace 𝓘(ℝ, W) x →L[ℝ] ℝ, ξ ≠ 0 →
      ∃ φ : X → ℝ, ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℝ) ∞ φ ∧ φ x = 0 ∧
        mfderiv 𝓘(ℝ, W) 𝓘(ℝ, ℝ) φ x = ξ ∧
        ∀ v : Ev x, exterior_action b P g ee eo x φ v
          (-Complex.I • (differential b P g h 0 ee eo).principalSymbol x ξ v) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := IndexInterop.SectionModel.externalBundle b P 0 _ ee
  let := IndexInterop.SectionModel.externalBundle b P 0 _ eo
  intro ξ hξ
  obtain ⟨φ, hφ, hz, hd, _, hs⟩ := dolbeault_symbol_scalar_evaluation b P g h 0 ee eo x ξ hξ
  have hsm := DolFirstJet.scalar_smoothOn b P (φ := Complex.ofReal ∘ φ)
    (Complex.ofRealCLM.contMDiff.comp hφ)
  refine ⟨φ, hφ, hz, hd, fun v ↦ ?_⟩
  obtain ⟨s, t, hv, ht, he⟩ := hs v
  have ht' : t = DolFirstJet.scalarSection (b := b) P 0 ee hsm s := by
    apply Subtype.ext
    funext y
    exact (ht y).trans (DolFirstJet.scalarSection_apply (b := b) P 0 ee hsm s y).symm
  rw [he, ht', smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  intro B e
  have hc := DolParitySymbol.section_operator_normal_commutator g h hsm ee eo s x B e
  simpa only [hz, Complex.ofReal_zero, zero_smul, sub_zero, hv] using hc


end IndexInterop
