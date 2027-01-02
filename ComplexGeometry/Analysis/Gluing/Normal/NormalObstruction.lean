module

public import ComplexGeometry.Analysis.Gluing.Normal.NormalTransitions
import ComplexGeometry.Analysis.Gluing.Arc.ArcObstruction
import ComplexGeometry.Analysis.Gluing.Arc.ArcParameters
import ComplexGeometry.Analysis.Gluing.Majorant.RemainderBound

/-!
# The first unresolved coefficient is an additive cocycle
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

theorem bounded_obstruction [CompleteSpace V] (hn : 0 < n) (h0 : a 0 = 0)
    (ha : ∀ k < n, A.Bounded k (b k) (a k))
    (he : ∀ k, 0 < k → k < n → G.Fits a k) :
    J.BoundedCocycle n (G.scale * nonlinear G.scale b n) (G.obstruction a n) where
  analytic := by
    intro i j z hi hj
    apply analyticAt_remainder (a := fun w k ↦ a k j w) (g := G.change i j)
      (q := G.expansion i j) hn _ _ (G.analytic hi hj)
    · filter_upwards [(A.isOpen i).mem_nhds hi,(A.isOpen j).mem_nhds hj] with w hw hw'
      exact G.series hw hw'
    · exact fun k hk ↦ (ha k hk).analytic hj
    · exact Eventually.of_forall fun w ↦ by simp [h0]
  add := by
    intro i j k z hi hj hk
    rw [← G.linear hi hj]
    exact remainder_comp (a := fun m ↦ a m k z) (b := fun m ↦ a m j z)
      (G.series hj hk) (G.series hi hk) (G.zero hj hk) (G.series hi hj) (G.compose hi hj hk)
      hn (by simp [h0]) (fun m hm hm' ↦ he m hm hm' hj hk)
  norm := by
    intro i j z hi hj
    exact norm_remainder (a := fun k ↦ a k j z) (G.norm hi hj)
      (fun k _ hk ↦ (ha k hk).norm hj)

/-- Extending the coefficients by a solution of the linear problem. -/
theorem fits_update (hn : 0 < n) {u : ι → ℂ → V}
    (hu : ∀ {i j z}, z ∈ A.U i → z ∈ A.U j → J.diff u i j z = G.obstruction a n i j z) :
    G.Fits (update a n u) n := by
  rw [G.fits_iff _ hn,update_self,G.obstruction_congr (a := update a n u) (c := a)
    (fun k hk ↦ update_of_ne hk.ne _ _)]
  exact hu

end Changes

end LinearPatches

end ComplexGeometry.ProjectiveGrowth
