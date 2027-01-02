module

import ComplexGeometry.Surface.Intersection.Twisted.Orthogonal
public import ComplexGeometry.Surface.Intersection.Twisted.Area
public import ComplexGeometry.Surface.Intersection.Twisted.Cutoff

/-!
# A local complement supported in one chart
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

variable {X ι : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι)
open Bundle TopologicalSpace

variable (e : E ≃ₗ[ℂ] ℂ × ℂ)

/-- Local complements with a nonnegative cutoff cannot cancel each other. -/
theorem local_complement (V : X → E) (hv : InCore (vectorCore L) V)
    (x : X) (c : C(X,ℝ)) (hc : tsupport c ⊆ (vectorCore L).baseSet x)
    (hn : ∀ y, 0 ≤ c y) :
    ∃ w : X → E, InCore (vectorCore (otherLine L)) w ∧
      ∀ y, 0 ≤ (surfaceArea e (V y) (w y)).re ∧
      (c y ≠ 0 → V y ≠ 0 → 0 < (surfaceArea e (V y) (w y)).re) := by
  let Y := vectorCore L
  let Z := vectorCore (otherLine L)
  let v (y : X) := Y.coordChange y x y (V y)
  have heq : Z.baseSet x = Y.baseSet x := frame_domain L x
  have hcv : ContinuousOn (fun y ↦ turn e (v y)) (Z.baseSet x) := by
    rw [heq]
    exact (continuous_turn e).comp_continuousOn fun y hy ↦ (inCore_at Y hv hy).continuousWithinAt
  refine ⟨_,localize Z x c (heq.symm ▸ hc) hcv,?_⟩
  intro y
  by_cases h : c y = 0
  · simp [h]
  by_cases hz : V y = 0
  · simp [hz, surfaceArea_apply]
  have hy : y ∈ Y.baseSet x := hc (subset_tsupport c h)
  have hy' : y ∈ Z.baseSet x := by rwa [heq]
  have hm : y ∈ Z.baseSet y := Z.mem_baseSet_at y
  have hpos := area_turn_pos e (in_frame_ne L hy hz)
  suffices 0 < (surfaceArea e (V y) ((c y : ℂ) • Z.coordChange x y y (turn e (v y)))).re from
    ⟨this.le, fun _ _ ↦ this⟩
  rw [← area_in_frame L e (V y) _ hy]
  change 0 < (surfaceArea e (v y)
    (Z.coordChange y x y ((c y : ℂ) • Z.coordChange x y y (turn e (v y))))).re
  rw [map_smul, Z.coordChange_comp x y x y ⟨⟨hy',hm⟩,hy'⟩,Z.coordChange_self x y hy',
      map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  exact mul_pos (lt_of_le_of_ne (hn y) (Ne.symm h)) hpos

end ComplexGeometry.SurfaceIndex
