module

public import ComplexGeometry.Analysis.Gluing.Normal.FirstNormalTerm
public import ComplexGeometry.Analysis.Gluing.Arc.AnalyticArc
public import ComplexGeometry.Analysis.Gluing.Arc.ArcObstruction
public import ComplexGeometry.Analysis.Gluing.Majorant.CompactExpansion

/-!
# Changes of coordinates along a projective line

Each change fixes the origin after subtracting the coordinates of the
marked point. The bound for the multilinear expansions is uniform over
the cover. Only their diagonal coefficients must be holomorphic.
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff

namespace ComplexGeometry.ProjectiveGrowth

open SeriesMajorant

namespace LinearPatches

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {A : Cover ι} {J : LinearPatches A V}

structure Changes (J : LinearPatches A V) where
  change : ι → ι → ℂ → V → V
  zero : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → change i j z 0 = 0
  compose : ∀ {i j k z}, z ∈ A.U i → z ∈ A.U j → z ∈ A.U k →
    change i j z ∘ change j k z =ᶠ[𝓝 0] change i k z
  analytic : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → AnalyticAt ℂ (uncurry (change i j)) (z,0)
  linear : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → ∀ v,
    fderiv ℂ (change i j z) 0 v = J.move i j z v
  expansion : ι → ι → ℂ → FormalMultilinearSeries ℂ V V
  series : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j →
    HasFPowerSeriesAt (change i j z) (expansion i j z) 0
  scale : ℝ
  pos : 1 ≤ scale
  norm : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → ∀ m, 2 ≤ m →
    ‖expansion i j z m‖ ≤ scale * scale ^ m

namespace Changes

variable (G : Changes J) {b : ℕ → ℝ} {a : ℕ → ι → ℂ → V} {n : ℕ}

/-- Compatibility of one coefficient on the overlap. -/
def Fits (a : ℕ → ι → ℂ → V) (n : ℕ) : Prop :=
  ∀ {i j z}, z ∈ A.U i → z ∈ A.U j →
    a n i z = substArc (G.expansion i j z) (fun k ↦ a k j z) n

/-- The obstruction to extending compatibility through order n. -/
def obstruction (a : ℕ → ι → ℂ → V) (n : ℕ) (i j : ι) (z : ℂ) : V :=
  remainder (G.expansion i j z) (fun k ↦ a k j z) n

theorem fits_iff (a : ℕ → ι → ℂ → V) (hn : 0 < n) :
    G.Fits a n ↔ ∀ {i j z}, z ∈ A.U i → z ∈ A.U j →
      J.diff (a n) i j z = G.obstruction a n i j z := by
  constructor
  · intro h i j z hi hj
    rw [diff,h hi hj,substArc_split _ (G.series hi hj) hn,G.linear hi hj,add_sub_cancel_left]
    rfl
  · intro h i j z hi hj
    rw [substArc_split _ (G.series hi hj) hn,G.linear hi hj,add_comm]
    exact sub_eq_iff_eq_add.mp (h hi hj)

theorem fits_congr {c : ℕ → ι → ℂ → V} (he : ∀ k ≤ n, a k = c k)
    (h : G.Fits a n) : G.Fits c n := by
  intro i j z hi hj
  rw [← he n le_rfl,h hi hj]
  exact substArc_congr _ fun k _ hk ↦ by rw [he k hk]

theorem obstruction_congr {c : ℕ → ι → ℂ → V} (he : ∀ k < n, a k = c k) :
    G.obstruction a n = G.obstruction c n := by
  funext i j z
  exact remainder_congr _ fun k _ hk ↦ by rw [he k hk]

end Changes

end LinearPatches

end ComplexGeometry.ProjectiveGrowth
