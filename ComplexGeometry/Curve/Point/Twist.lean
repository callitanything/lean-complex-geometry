module

import ComplexGeometry.Curve.Divisor.DivisorPresentation
public import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.Curve.Point.Index
import ComplexGeometry.Curve.RiemannRoch.DivisorIndex

/-!
# Twisting into the effective cone at any chosen point
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

open CurveDivisor

variable {B : Type} {ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]
  (L : LineCocycle ℂ B ι)

/-- A twist supported at a prescribed point suffices to give a nonzero section. -/
theorem exists_section_pointTwist (b : B) (n : ℕ) (hn : -L.index01 < n) :
    ∃ s : (L.tensor (line (n • point b))).sections, s ≠ 0 := by
  apply exists_section_of_index01_pos
  rw [index01_tensor_divisor, map_nsmul, degree_point, nsmul_eq_mul, mul_one]
  omega

theorem exists_common_effective_twist (b : B) :
    ∃ D : Function.locallyFinsupp B ℤ, 0 ≤ D ∧
      ∃ s : (L.tensor (line D)).sections, s ≠ 0 := by
  let n := (-L.index01).toNat + 1
  exact ⟨n • point b, nsmul_nonneg (point_nonneg b) n,
    L.exists_section_pointTwist b n (by omega)⟩

end ComplexGeometry.LineCocycle
