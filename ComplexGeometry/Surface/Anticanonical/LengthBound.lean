module

import ComplexGeometry.Surface.Anticanonical.FinitePair
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
import ComplexGeometry.Surface.Intersection.Length.Euler

/-!
# A local bound for the two equations
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections}

omit [ConnectedSpace M] in
theorem localIntersection_le_intersectionNumber {κ : Type*} {K : LineCocycle E M κ}
    {v : K.sections} (d : finrank ℂ E = 2)
    (hs : Dense {x | s.val x ≠ 0}) (hf : (commonZeros s v).Finite) (x : M) :
    (localIntersection s v x : ℤ) ≤ H.intersectionNumber d K := by
  by_cases hx : x ∈ commonZeros s v
  · rw [intersectionNumber_eq_sum_commonZeros d hs hf]
    exact Finset.single_le_sum (f := fun y ↦ (localIntersection s v y : ℤ))
      (fun y _ ↦ Int.natCast_nonneg _) (hf.mem_toFinset.mpr hx)
  rw [localIntersection_eq_zero s v x hx, Nat.cast_zero]
  exact intersectionNumber_nonneg d hs hf

theorem localIntersection_with_square_le_two (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (ha : a ∈ commonZeros s t) (hn : ∀ c : ℂ, t ≠ c • s) (hv : u.val a ≠ 0)
    (c b : ℂ) (x : M) :
    FiniteDimensional ℂ (IntersectionAlgebra (t - c • s) (u - b • H.powSection s 2) x) ∧
      localIntersection (t - c • s) (u - b • H.powSection s 2) x ≤ 2 := by
  have hf := finite_commonZeros_with_square hu hp ha hn hv c b
  refine ⟨finiteDimensional_intersectionAlgebra x hf, ?_⟩
  have hl := localIntersection_le_intersectionNumber d
    (H.dense_nonzero (sub_ne_zero.mpr (hn c))) hf x
  rw [intersectionNumber_power_right,hu,mul_one] at hl
  exact_mod_cast hl

end ComplexGeometry.LineCocycle
