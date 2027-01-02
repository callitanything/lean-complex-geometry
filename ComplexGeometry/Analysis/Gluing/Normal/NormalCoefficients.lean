module

import ComplexGeometry.Analysis.Gluing.Normal.NormalRecursion
public import ComplexGeometry.Analysis.Gluing.Normal.NormalTransitions
import ComplexGeometry.Analysis.Gluing.Majorant.GeometricMajorant
import ComplexGeometry.Analysis.Gluing.Majorant.RecursiveCoefficients
import ComplexGeometry.Analysis.Gluing.Normal.FirstNormalTerm
import ComplexGeometry.Analysis.Gluing.Normal.NormalSplitting

/-!
# A geometrically bounded solution of all coefficient equations
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

open SeriesMajorant

namespace LinearPatches

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {A : Cover ι} {J : LinearPatches A V}

namespace Changes

variable (G : Changes J) {b : ℕ → ℝ} {a : ℕ → ι → ℂ → V} {n : ℕ}

/-- A solution with a common radius after scaling the normal coordinate. -/
structure Solution (P : J.NegativeNormal) where
  coeff : ι → ℂ → ℕ → V
  scale : ℝ
  pos : 1 ≤ scale
  zero : ∀ i z, coeff i z 0 = 0
  normal : ∀ {i z}, z ∈ A.U i → P.project i z (coeff i z 1) = 1
  analytic : ∀ {i z}, z ∈ A.U i → ∀ k, AnalyticAt ℂ (fun w ↦ coeff i w k) z
  bound : ∀ {i z}, z ∈ A.U i → ∀ k, ‖coeff i z k‖ ≤ (scale * weight z) ^ k
  fits : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → ∀ k, 0 < k →
    coeff i z k = substArc (G.expansion i j z) (coeff j z) k

theorem exists_solution [Fintype ι] [CompleteSpace V] (P : J.NegativeNormal) :
    Nonempty (G.Solution P) := by
  obtain ⟨M,d,hM,hd,hp,he⟩ := P.exists_first
  obtain ⟨C,hC,solve⟩ := P.exists_bound
  obtain ⟨b,hb⟩ := exists_majorant M (C * G.scale) G.scale
  have hstep (a : ℕ → ι → ℂ → V) (n : ℕ) (ha : ∀ k < n, G.Step P b a k) :
      ∃ u, G.Step P b (update a n u) n := by
    rcases n with _ | _ | n
    · exact ⟨0,G.step_zero hb a⟩
    · exact ⟨d,G.step_one hb a hd hp he⟩
    · exact G.step_higher hM hC hb solve (by omega) ha
  obtain ⟨a,ha⟩ := exists_sequence (G.Step P b) (G.step_congr) hstep
  obtain ⟨D,hD,hb'⟩ := hb.geometric hM (one_le_mul_of_one_le_of_one_le hC G.pos) G.pos
  refine ⟨⟨fun i z k ↦ a k i z,D,hD,?_,(ha 1).first rfl,?_,?_,?_⟩⟩
  · intro i z
    simp [(ha 0).zero rfl]
  · exact fun hi k ↦ (ha k).bound.analytic hi
  · intro i z hi k
    rw [mul_pow]
    exact ((ha k).bound.norm hi).trans
      (mul_le_mul_of_nonneg_right (hb' k) (pow_nonneg (weight_pos z).le k))
  · exact fun hi hj k hk ↦ (ha k).fits hk hi hj

end Changes

end LinearPatches

end ComplexGeometry.ProjectiveGrowth
