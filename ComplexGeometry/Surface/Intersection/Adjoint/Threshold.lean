module

public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference
import ComplexGeometry.Surface.Divisor.Cohomology.CompactRiemannRoch

/-!
# A curve computing the last nonnegative adjoint parameter
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}

/-- The set is defined by the curve test alone and allows real parameters. -/
theorem IsNefOnCurves.isGreatest_adjoint_of_component
    {n m : ℤ} (h : ((H.power n).tensor ((canonicalLine E M).power m)).IsNefOnCurves d) (hn : 0 < n)
    {S : Set M} (C : IsAnalyticHypersurface E S) (hi : IsIrreducibleAnalyticSubset E S)
    (ho : ((H.power n).tensor ((canonicalLine E M).power m)).intersectionNumber d C.reducedLine = 0)
    (hk : (canonicalLine E M).intersectionNumber d C.reducedLine = -2) :
    (m : ℝ) / n = H.intersectionNumber d C.reducedLine / (2 : ℝ) ∧
    IsGreatest {u : ℝ | ∀ (T : Set M) (A : IsAnalyticHypersurface E T),
        IsIrreducibleAnalyticSubset E T →
          0 ≤ (H.intersectionNumber d A.reducedLine : ℝ) +
            u * (canonicalLine E M).intersectionNumber d A.reducedLine}
      (H.intersectionNumber d C.reducedLine / (2 : ℝ)) := by
  rw [intersectionNumber_tensor_left,intersectionNumber_power_left,
    intersectionNumber_power_left,hk] at ho
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (m : ℝ) / n = H.intersectionNumber d C.reducedLine / (2 : ℝ) := by
    rw [div_eq_div_iff hn'.ne' (by norm_num)]
    have hh : n * H.intersectionNumber d C.reducedLine = m * 2 := by linarith
    rw [mul_comm _ (n : ℝ)]
    exact_mod_cast hh.symm
  refine ⟨he,?_,?_⟩
  · intro T A ha
    rw [← he]
    apply nonneg_of_mul_nonneg_right _ hn'
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hn'.ne']
    have hl := h A ha
    rw [intersectionNumber_tensor_left,intersectionNumber_power_left,
      intersectionNumber_power_left] at hl
    exact_mod_cast hl
  · intro u hu
    have ht := hu S C hi
    rw [hk] at ht
    push_cast at ht
    linarith

end ComplexGeometry.LineCocycle
