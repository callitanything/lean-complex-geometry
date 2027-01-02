module

public import ComplexGeometryHRR.DolbeaultSymbolEvaluation
public import ComplexGeometry.Analysis.Dolbeault.SectionSymbolEquiv
public import ComplexGeometry.Analysis.Dolbeault.ParityCoordinates

@[expose] public section

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ComplexGeometry ComplexGeometry.DolCoordinates ComplexGeometry.FrechetOperator
open scoped ContDiff Manifold

noncomputable section
namespace IndexInterop

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)
  (g : Fundamental.Metric b) (h : P.Metric)
  {ke ko : ℕ}
  (ee : Model ke ≃L[ℂ] DolParityCoordinates.Model n r 0)
  (eo : Model ko ≃L[ℂ] DolParityCoordinates.Model n r 1)

local notation "E" => VectorBundleCore.Fiber (productCore b P 0 (fun i : Fin (n+1) ↦ evenDegree i) ee)
local notation "F" => VectorBundleCore.Fiber (productCore b P 0 (fun i : Fin (n+1) ↦ evenDegree i + 1) eo)

/-- The index library's principal symbol is i times a single fiber equivalence. -/
theorem dolbeault_symbol_equiv (x : X) :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact (RealSpace (n*2)) X
    letI := IndexInterop.SectionModel.externalBundle b P 0 _ ee
    letI := IndexInterop.SectionModel.externalBundle b P 0 _ eo
    ∀ ξ : TangentSpace 𝓘(ℝ, RealSpace (n*2)) x →L[ℝ] ℝ, ξ ≠ 0 →
      ∃ T : E x ≃ₗ[ℂ] F x, ∀ v : E x,
        (differential b P g h 0 ee eo).principalSymbol x ξ v = Complex.I • T v := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact (RealSpace (n*2)) X
  let := IndexInterop.SectionModel.externalBundle b P 0 _ ee
  let := IndexInterop.SectionModel.externalBundle b P 0 _ eo
  intro ξ hξ
  obtain ⟨φ, hφ, hz, _, hne, hs⟩ := dolbeault_symbol_scalar_evaluation b P g h 0 ee eo x ξ hξ
  have hsm := DolFirstJet.scalar_smoothOn b P (φ := Complex.ofReal ∘ φ)
    (Complex.ofRealCLM.contMDiff.comp hφ)
  obtain ⟨T, hT⟩ := DolParitySymbol.exists_section_commutator_equiv g h hsm ee eo x
    (hne (fixedDisplay b P x) (fixedDisplay_mem b P x))
  refine ⟨T, fun v ↦ ?_⟩
  obtain ⟨s, t, hv, ht, he⟩ := hs v
  have ht' : t = DolFirstJet.scalarSection (b := b) P 0 ee hsm s := by
    apply Subtype.ext
    funext y
    exact (ht y).trans (DolFirstJet.scalarSection_apply (b := b) P 0 ee hsm s y).symm
  rw [he, ht']
  have hts := hT s
  rw [hz, Complex.ofReal_zero, zero_smul, sub_zero, hv] at hts
  exact congrArg (Complex.I • ·) hts

/-- Ellipticity for holomorphic degree zero and coefficients of arbitrary finite rank. -/
theorem dolbeault_elliptic :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact (RealSpace (n*2)) X
    letI := IndexInterop.SectionModel.externalBundle b P 0 _ ee
    letI := IndexInterop.SectionModel.externalBundle b P 0 _ eo
    (differential b P g h 0 ee eo).IsElliptic := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact (RealSpace (n*2)) X
  let := IndexInterop.SectionModel.externalBundle b P 0 _ ee
  let := IndexInterop.SectionModel.externalBundle b P 0 _ eo
  intro x ξ hξ
  obtain ⟨T, hT⟩ := dolbeault_symbol_equiv b P g h ee eo x ξ hξ
  have hmul : Function.Bijective (fun w : F x ↦ Complex.I • w) :=
    (isUnit_iff_ne_zero.mpr Complex.I_ne_zero).smul_bijective
  rw [show ⇑((differential b P g h 0 ee eo).principalSymbol x ξ) =
      (fun w : F x ↦ Complex.I • w) ∘ T from funext hT]
  exact hmul.comp T.bijective


end IndexInterop
