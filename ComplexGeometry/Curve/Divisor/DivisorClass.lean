module

public import ComplexGeometry.Curve.Divisor.DivisorLine
public import ComplexGeometry.LineBundle.Picard.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Addition of divisors and tensor product

The local equations are multiplicative off the center, even when
the two multiplicities have opposite signs. Compare transitions on
common neighborhoods where all three charts are available.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  (D : Function.locallyFinsupp B ℤ) {a b x : B}
  [IsManifold 𝓘(ℂ) ∞ B]
  (D' : Function.locallyFinsupp B ℤ)

/-- The tensor isomorphism preserves preferred scalar values. -/
@[expose] def tensorIso : ((line D).tensor (line D')).Iso (line (D + D')) := by
  let : T1Space B := ChartedSpace.t1Space ℂ B
  exact LineCocycle.isoOfFactorEq _ _ (by
    intro x
    filter_upwards [(domain D x).isOpen.mem_nhds (mem_domain D x),
      (domain D' x).isOpen.mem_nhds (mem_domain D' x),
      (domain (D + D') x).isOpen.mem_nhds (mem_domain (D + D') x)] with y hy hy' hy''
    change factor D y x y * factor D' y x y = factor (D + D') y x y
    by_cases h : y = x
    · subst y
      simp [factor]
    · have hD := eq_zero_of_mem_domain D hy h
      have hD' := eq_zero_of_mem_domain D' hy' h
      have hz : curveParameter x y ≠ 0 := (curveParameter_eq_zero_iff hy.1).not.mpr h
      simp [factor, h, equation, hD, hD', zpow_add₀ hz]
  )

/-- The tensor comparison acts as one in the preferred frames. -/
theorem tensorIso_apply (x : B) : (tensorIso D D').hom.val x = 1 := by
  rfl

/-- The divisor line of a sum has the product of the two Picard classes. -/
theorem picardClass_add : (line (D + D')).picardClass =
    (line D).picardClass * (line D').picardClass := by
  exact (tensorIso D D').picardClass_eq.symm.trans (LineCocycle.picardClass_tensor _ _)

variable (B) in
/-- The divisor class homomorphism, with multiplicative notation on the source. -/
@[expose] def toPicard : Multiplicative (Function.locallyFinsupp B ℤ) →* PicardGroup ℂ B where
  toFun d := (line d.toAdd).picardClass
  map_one' := by
    have h := picardClass_add (0 : Function.locallyFinsupp B ℤ) 0
    simp only [zero_add] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  map_mul' := by
    intro a b
    exact picardClass_add a.toAdd b.toAdd

theorem picardClass_zsmul (m : ℤ) :
    (line (m • D)).picardClass = (line D).picardClass ^ m := by
  have h := (toPicard B).map_zpow (Multiplicative.ofAdd D) m
  exact h

end ComplexGeometry.CurveDivisor
