module

public import ComplexGeometry.Curve.Divisor.DivisorChart
public import ComplexGeometry.LineBundle.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The holomorphic line of an integral divisor on a smooth curve

On an overlap the multiplier from the first frame to the second is
the second local equation divided by the first. Positive multiplicity
allows a pole in the meromorphic description of a section.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  (D : Function.locallyFinsupp B ℤ) {a b x : B}

/-- Transition between two frames of the divisor line. -/
@[expose] def factor (a b x : B) : ℂ :=
  if a = b then 1 else equation D b x / equation D a x

variable [IsManifold 𝓘(ℂ) ∞ B]

/-- The line commonly denoted by $\mathcal O(D)$. -/
@[expose] def line : LineCocycle ℂ B B := by
  let : T1Space B := ChartedSpace.t1Space ℂ B
  exact {
      domain := domain D
      indexAt := id
      mem_domain := mem_domain D
      factor := factor D
      regular := by
        intro i j
        by_cases h : i = j
        · subst j
          have he : factor D i i = (fun _ ↦ 1) := by funext z; simp [factor]
          rw [he]
          exact contMDiffOn_const
        · intro y hy
          have ha := contMDiffAt_equation D hy.1 hy.2 h
          have hb := contMDiffAt_equation D hy.2 hy.1 (Ne.symm h)
          have hn := equation_ne_zero D hy.1 hy.2 h
          have he : factor D i j = fun z ↦ equation D j z / equation D i z := by
            funext z
            simp [factor, h]
          rw [he]
          exact (hb.div₀ ha hn).contMDiffWithinAt
      self := by
        intro i y hy
        simp [factor]
      comp := by
        intro i j k y hi hj hk
        by_cases hij : i = j
        · subst j
          simp [factor]
        by_cases hjk : j = k
        · subst k
          simp [factor]
        by_cases hik : i = k
        · subst k
          have hi0 := equation_ne_zero D hi hj hij
          have hj0 := equation_ne_zero D hj hi (Ne.symm hij)
          simp only [factor, ↓reduceIte, hij, Ne.symm hij, ↓reduceIte]
          field_simp
        · have hi0 := equation_ne_zero D hi hj hij
          have hj0 := equation_ne_zero D hj hk hjk
          simp only [factor, hij, hjk, hik, ↓reduceIte]
          field_simp

  }

/-- Off the center the preferred scalar is the meromorphic function itself. -/
theorem coeff_of_ne {a x : B} (f : B → ℂ) (hx : x ∈ domain D a) (hne : x ≠ a) :
    (line D).coeff f a x = equation D a x * f x := by
  have hz : D x = 0 := eq_zero_of_mem_domain D hx hne
  simp [LineCocycle.coeff, line, factor, hne, equation, hz]

theorem coeff_of_eq_zero {a x : B} (f : B → ℂ) (hx : x ∈ domain D a) (ha : D a = 0) :
    (line D).coeff f a x = f x := by
  by_cases h : x = a
  · subst x
    simp [LineCocycle.coeff, line, factor]
  · rw [coeff_of_ne D f hx h]
    simp [equation, ha]

end ComplexGeometry.CurveDivisor
