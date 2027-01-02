module

import ComplexGeometry.Sheaf.Comparison.Real.IrrationalPeriods
import ComplexGeometry.LineBundle.Exponential.Kernel
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic

/-!
# Infinite order of an irrational twist
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  [CompactSpace M] [PreconnectedSpace M] [T2Space M]

namespace PicardGroup

variable (E)

/-- A nonzero rational class gives an infinite-order holomorphic line
bundle after multiplication by any irrational real number. -/
theorem exponentialClass_irrational_pow_ne_one
    {r : ℝ} (hr : Irrational r) {x : RationalCohomology M 1} (hx : x ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    exponentialClass ((r : ℂ) • rationalToHolomorphic E M 1 x) ^ n ≠ 1 := by
  intro hp
  let z : holomorphicCohomology E M 1 := (r : ℂ) • rationalToHolomorphic E M 1 x
  have hz : n • z ∈ (exponential E M).ker := by
    change (exponential E M) (n • z) = 0
    rw [map_nsmul]
    change Additive.ofMul (exponentialClass z ^ n) = Additive.ofMul 1
    exact congrArg Additive.ofMul hp
  rw [ker_exponential] at hz
  obtain ⟨a, ha⟩ := hz
  have hrational : (r : ℂ) • rationalToHolomorphic E M 1 (n • x) =
      rationalToHolomorphic E M 1 (Singular.withRationalCoefficients M 1 a) := by
    rw [rationalToHolomorphic_integral]
    calc
      (r : ℂ) • rationalToHolomorphic E M 1 (n • x) = n • z := by
        rw [map_nsmul]
        change (r : ℂ) • (n • rationalToHolomorphic E M 1 x) =
          n • ((r : ℂ) • rationalToHolomorphic E M 1 x)
        exact smul_comm (r : ℂ) n _
      _ = _ := ha.symm
  have hx' : n • x = 0 := (eq_zero_of_irrational_smul_rationalToHolomorphic E hr hrational).1
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  apply hx
  have hq : (n : ℚ) • x = 0 := by simpa only [Nat.cast_smul_eq_nsmul] using hx'
  exact (smul_eq_zero.mp hq).resolve_left hnq

end PicardGroup

end ComplexGeometry
