module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.NumericalPart
import ComplexGeometry.Surface.Elliptic.Adjunction.AdjointEuler
import ComplexGeometry.Surface.Divisor.Connected.SupportConnected
import ComplexGeometry.Surface.Adjunction.DivisorClassEuler
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CanonicalDegree
import ComplexGeometry.Surface.AlgebraicDimension.Zero.Intersection
import ComplexGeometry.Surface.Divisor.Connected.NumericallyConnectedUnit

/-!
# Effective divisors of nonnegative square in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)

namespace LineCocycle

variable (hs : s ≠ 0) (hsq : 0 ≤ L.intersectionNumber d L)

include ha hs hsq

theorem arithmeticGenus_eq_one_of_nonneg :
    arithmeticGenus s = 1 := by
  have h := arithmeticGenus_adjunction_of_ne_zero d hs
  rw [intersectionNumber_eq_zero_of_algebraicDimension_zero d ha hs hsq,
    intersectionNumber_eq_zero_of_algebraicDimension_zero d ha hs hsq] at h
  omega

/-- Twisting by such a divisor leaves the Euler characteristic of every line unchanged. -/
theorem holomorphicEulerChar_homLine_of_nonneg (A : LineCocycle E X κ) :
    (L.homLine A).holomorphicEulerChar = A.holomorphicEulerChar := by
  rw [holomorphicEulerChar_sub_divisor d A (dense_nonzero hs),
    intersectionNumber_eq_zero_of_algebraicDimension_zero d ha hs hsq,
    arithmeticGenus_eq_one_of_nonneg d ha hs hsq]
  ring

theorem holomorphicEulerChar_tensor_of_nonneg (A : LineCocycle E X κ) :
    (A.tensor L).holomorphicEulerChar = A.holomorphicEulerChar := by
  have h := holomorphicEulerChar_homLine_of_nonneg d ha hs hsq (A.tensor L)
  have he : (L.homLine (A.tensor L)).picardClass = A.picardClass := by
    simp [homLine, picardClass_tensor, picardClass_dual, mul_left_comm, mul_comm]
  exact h.symm.trans (holomorphicEulerChar_eq_of_picardClass he)

end LineCocycle

include ha in
/-- A nonempty pluricanonical divisor contains a numerically connected
part whose structure sheaf has a single independent section in each of
degrees zero and one. -/
theorem IsMinimalSurface.exists_genus_one_part (hm : IsMinimalSurface E X)
    {m : ℤ} (hp : 0 < m) {u : ((canonicalLine E X).power m).sections}
    (hu : u ≠ 0) (hz : ∃ x, u.val x = 0) :
    ∃ (μ : Type) (J : LineCocycle E X μ) (t : J.sections) (B : IsCompactDivisor t),
      DividesSection t u ∧ B.IsNumericallyConnected hm.dimension ∧
      J.intersectionNumber hm.dimension J = 0 ∧ IsConnected {x | t.val x = 0} ∧
      arithmeticGenus t = 1 ∧ finrank ℂ (moduleCohomology (divisorStructureModule t) 0) = 1 ∧
      finrank ℂ (moduleCohomology (divisorStructureModule t) 1) = 1 := by
  have D := IsCompactDivisor.of_dense (dense_nonzero hu)
  have hsq : 0 ≤ ((canonicalLine E X).power m).intersectionNumber hm.dimension
      ((canonicalLine E X).power m) := by
    rw [intersectionNumber_power_left]
    exact mul_nonneg hp.le (hm.canonical_nonneg_of_algebraicDimension_zero ha hu)
  obtain ⟨μ,J,t,B,hf,hc,hJ⟩ := D.exists_numericallyConnected_part hm.dimension ha hz hsq
  have ht : t ≠ 0 := by
    obtain ⟨x,hx⟩ := B.dense.nonempty
    exact fun h ↦ hx (congrFun (congrArg Subtype.val h) x)
  have hg := arithmeticGenus_eq_one_of_nonneg hm.dimension ha ht hJ.ge
  refine ⟨μ,J,t,B,hf,hc,hJ,hc.isConnected B hm.dimension,hg,hc.finrank_structure B hm.dimension,?_⟩
  exact_mod_cast (B.finrank_structure_one hm.dimension hc).trans hg

end ComplexGeometry
