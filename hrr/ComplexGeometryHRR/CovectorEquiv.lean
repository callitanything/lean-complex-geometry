module

public import ComplexGeometryHRR.CovectorCoordinates
public import Mathlib.Analysis.InnerProductSpace.Dual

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

omit [T2Space X] [CompactSpace X] in
theorem covectorCoordinates_jet (x : X) (B : Mat n) :
    letI := DolbeaultRealAtlas.charted b
    let a := fixedDisplay b P x
    ∀ (φ : X → ℝ), ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℝ) ∞ φ →
      mfderiv 𝓘(ℝ, W) 𝓘(ℝ, ℝ) φ x ≠ 0 →
      covectorCoordinates b P x B (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, ℝ) φ x) =
        (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm
          (dualSide .anti B (φ ∘ a.e.symm) (a.e x)) := by
  let := DolbeaultRealAtlas.charted b
  intro a φ hφ hne
  have hd := (covector_display b P a (fixedDisplay_mem b P x) φ hφ hne).1
  erw [dual_of_derivative B hd, display_covector_jet b P x φ hφ]
  rfl

theorem covectorCoordinates_injective (x : X) (B : Mat n) (hB : IsUnit B) :
    letI := DolbeaultRealAtlas.charted b
    Function.Injective (covectorCoordinates b P x B) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  apply (injective_iff_map_eq_zero _).mpr
  intro ξ h0
  by_contra hξ
  obtain ⟨φ, hφ, _, hd⟩ := exists_scalar_jet x ξ
  subst ξ
  obtain ⟨hf, hn⟩ := covector_display b P _ (fixedDisplay_mem b P x) φ hφ hξ
  have hpos := real_symbol_positive hB hf hn
  rw [covectorCoordinates_jet b P x B φ hφ hξ] at h0
  have he := (map_eq_zero_iff _ (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm.injective).mp h0
  erw [he] at hpos
  simp at hpos

/-- The covector parameter is an isomorphism of real vector spaces. -/
def covectorEquiv (x : X) (B : Mat n) (hB : IsUnit B) :
    letI := DolbeaultRealAtlas.charted b
    (TangentSpace 𝓘(ℝ, W) x →L[ℝ] ℝ) ≃ₗ[ℝ] Euclidean n := by
  let := DolbeaultRealAtlas.charted b
  refine LinearEquiv.ofInjectiveOfFinrankEq (covectorCoordinates b P x B)
    (covectorCoordinates_injective b P x B hB) ?_
  change Module.finrank ℝ (W →L[ℝ] ℝ) = _
  have e : W ≃ₗ[ℝ] Euclidean n :=
    (DolbeaultRealAtlas.toComplex n).toLinearEquiv.trans
      ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm.toLinearEquiv.restrictScalars ℝ)
  exact (InnerProductSpace.toDual ℝ W).toLinearEquiv.finrank_eq.symm.trans e.finrank_eq


end IndexInterop
