module

public import ComplexGeometry.Analysis.Gluing.Normal.NormalCoefficients
import ComplexGeometry.Analysis.Gluing.Arc.AnalyticArc
import ComplexGeometry.Analysis.Gluing.Arc.ConvergentArc

/-!
# Convergent coordinate arcs along the affine chart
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

namespace Solution

variable {G} {P : J.NegativeNormal} (S : G.Solution P) {i j : ι} {z t : ℂ}

/-- Holomorphic corrections measured from the point with coordinate z. -/
def value (i : ι) (z t : ℂ) : V := (arc (S.coeff i z)).sum t

@[simp] theorem value_zero (i : ι) (z : ℂ) : S.value i z 0 = 0 := by
  rw [value,arc_zero,S.zero]

theorem scale_pos : 0 < S.scale := one_pos.trans_le S.pos

theorem analytic_value [CompleteSpace V] (hi : z ∈ A.U i)
    (ht : ‖t‖ * (S.scale * weight z) < 1) :
    AnalyticAt ℂ (uncurry (S.value i)) (z,t) :=
  analyticAt_arc_sum (a := S.coeff i) (d := fun x ↦ S.scale * weight x)
    (A.isOpen i) (continuous_const.mul (continuous_const.max continuous_norm)) hi ht
    (fun _ hx ↦ S.analytic hx) (fun _ hx ↦ S.bound hx)

theorem norm_value [CompleteSpace V] (hi : z ∈ A.U i)
    (ht : ‖t‖ * (S.scale * weight z) ≤ 1/2) :
    ‖S.value i z t‖ ≤ 2 * (‖t‖ * (S.scale * weight z)) :=
  arc_norm_sum (mul_pos S.scale_pos (weight_pos z)) (S.bound hi) (S.zero _ _) ht

theorem first [CompleteSpace V] (hi : z ∈ A.U i) :
    P.project i z (fderiv ℂ (S.value i z) 0 1) = 1 := by
  change P.project i z (fderiv ℂ (arc (S.coeff i z)).sum 0 1) = 1
  rw [arc_first (mul_pos S.scale_pos (weight_pos z)) (S.bound hi),S.normal hi]

theorem compatible [CompleteSpace V] (hi : z ∈ A.U i) (hj : z ∈ A.U j) :
    S.value i z =ᶠ[𝓝 0] G.change i j z ∘ S.value j z :=
  arc_eventuallyEq (G.series hi hj) (G.zero hi hj)
    (has_arc (mul_pos S.scale_pos (weight_pos z)) (S.bound hj)) (S.zero _ _)
    (has_arc (mul_pos S.scale_pos (weight_pos z)) (S.bound hi)) (S.zero _ _) (S.fits hi hj)

end Solution

end Changes

end LinearPatches

end ComplexGeometry.ProjectiveGrowth
