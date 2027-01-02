module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.CanonicalDegree
import ComplexGeometry.Surface.AlgebraicDimension.Zero.MinimalModels
import ComplexGeometry.Surface.MinimalModel.Square
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Surface.AlgebraicDimension.Zero.Intersection
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# Numerical triviality of an effective canonical power on a minimal surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

namespace IsMinimalSurface

variable (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
  (hk : kodairaDimension E X ≠ ⊥)

include ha hk

/-- A positive effective multiple has nonnegative square, hence all
its intersection numbers are zero. Cancel the positive multiple. -/
theorem canonical_intersection_eq_zero {ι : Type*} (L : LineCocycle E X ι) :
    L.intersectionNumber hm.dimension (canonicalLine E X) = 0 := by
  obtain ⟨m,hm',s,hs⟩ := kodairaDimension_ne_bot_iff_exists_section.mp hk
  have h := hm.canonical_nonneg_of_algebraicDimension_zero ha hs
  have hsquare : 0 ≤ ((canonicalLine E X).power (m : ℤ)).intersectionNumber hm.dimension
      ((canonicalLine E X).power (m : ℤ)) := by
    rw [intersectionNumber_power_left]
    exact mul_nonneg (Int.natCast_nonneg _) h
  have he := intersectionNumber_eq_zero_of_algebraicDimension_zero hm.dimension ha hs hsquare L
  rw [intersectionNumber_power_right] at he
  exact (mul_eq_zero.mp he).resolve_left (Int.natCast_pos.mpr hm').ne'

theorem canonicalSquare_eq_zero_of_algebraicDimension_zero :
    canonicalSquare X hm.dimension = 0 :=
  hm.canonical_intersection_eq_zero ha hk _

include hm in
omit hk in
theorem arithmeticGenus_canonicalPower {m : ℤ} (hp : 0 < m)
    {s : ((canonicalLine E X).power m).sections} (hs : s ≠ 0) :
    arithmeticGenus s = 1 := by
  have hk' : kodairaDimension E X ≠ ⊥ :=
    kodairaDimension_ne_bot_iff_exists_section.mpr
      ⟨m.toNat,by omega,by rw [Int.toNat_of_nonneg hp.le]; exact ⟨s,hs⟩⟩
  have h := arithmeticGenus_adjunction_of_ne_zero hm.dimension hs
  simp only [intersectionNumber_power_right,hm.canonical_intersection_eq_zero ha hk',mul_zero] at h
  omega

end IsMinimalSurface

/-- The canonical square of the original surface counts the contractions
with a minus sign when the Kodaira dimension is nonnegative. -/
theorem MinimalModel.canonicalSquare_of_algebraicDimension_zero
    (M : MinimalModel E X) (ha : algebraicDimension E X = 0) (hk : kodairaDimension E X ≠ ⊥) :
    canonicalSquare X M.finrank = -(M.steps : ℤ) := by
  have h := M.minimal.canonicalSquare_eq_zero_of_algebraicDimension_zero
    (M.algebraicDimension_eq_zero ha) (M.kodairaDimension_eq ▸ hk)
  rw [M.canonicalSquare_eq] at h
  exact eq_neg_of_add_eq_zero_left h

end ComplexGeometry
