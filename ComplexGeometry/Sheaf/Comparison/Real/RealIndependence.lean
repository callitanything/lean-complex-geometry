module

import ComplexGeometry.Sheaf.Comparison.Real.RealHolomorphic
import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientScalar
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic

/-!
# Rational degree-one periods remain independent over the reals

An arbitrary rational linear functional on the real coefficients can
be applied after the real relation has been lifted back to cohomology.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open ANNS.AlgebraicTopology
open ANNS.ChapterII.OrderedCech.TopologicalComparison

variable {E : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [PreconnectedSpace M] [T2Space M]
  {I : Type} [Fintype I]

variable (E)

theorem rationalRelation_of_realRelation (x : I → RationalCohomology M 1) (a : I → ℝ)
    (h : (∑ i, (a i : ℂ) • rationalToHolomorphic E M 1 (x i)) = 0) (l : ℝ →ₗ[ℚ] ℚ) :
    (∑ i, l (a i) • x i) = 0 := by
  classical
  let q : ℚ →+ ℂ := (Rat.castHom ℂ).toAddMonoidHom
  let k (i : I) : ℚ →ₗ[ℤ] ℝ := (LinearMap.toSpanSingleton ℚ ℝ (a i)).restrictScalars ℤ
  let z (i : I) : SingularCohomology M ℝ 1 :=
    ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap
      (ANNS.SmallSingular.singular (TopCat.of M)) (k i) 1 (rationalCohomologyEquiv M 1 (x i))
  have hk (i : I) : Complex.ofRealHom.toAddMonoidHom.comp (k i).toAddMonoidHom = (a i : ℂ) • q := by
    ext t
    simp [k, q, Rat.smul_def, mul_comm]
  have hz : (∑ i, z i) = 0 := by
    apply (injective_realToHolomorphic_one E M)
    rw [map_sum, map_zero]
    calc
      _ = ∑ i, (a i : ℂ) • rationalToHolomorphic E M 1 (x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        change singularToHolomorphic E M Complex.ofRealHom.toAddMonoidHom 1
          (ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap
            (ANNS.SmallSingular.singular (TopCat.of M)) (k i) 1
              (rationalCohomologyEquiv M 1 (x i))) = _
        rw [singularToHolomorphic_coeff, hk, singularToHolomorphic_smul]
        rfl
      _ = 0 := h
  let L : ℝ →+ ℂ := q.comp l.toAddMonoidHom
  have hL (i : I) : L.comp (k i).toAddMonoidHom = (l (a i) : ℂ) • q := by
    ext t
    simp [L, q, k, map_smul, mul_comm]
  have hh := congrArg (singularToHolomorphic E M L 1) hz
  rw [map_sum, map_zero] at hh
  have ht (i : I) : singularToHolomorphic E M L 1 (z i) =
      (l (a i) : ℂ) • rationalToHolomorphic E M 1 (x i) := by
    change singularToHolomorphic E M L 1
      (ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap
        (ANNS.SmallSingular.singular (TopCat.of M)) (k i) 1
          (rationalCohomologyEquiv M 1 (x i))) = _
    rw [singularToHolomorphic_coeff, hL, singularToHolomorphic_smul]
    rfl
  simp_rw [ht] at hh
  apply (injective_rationalToHolomorphic_one E M)
  rw [map_sum, map_zero]
  simpa only [map_smul, Rat.cast_smul_eq_qsmul] using hh

theorem realIndependent_rationalToHolomorphic
    {x : I → RationalCohomology M 1} (hx : LinearIndependent ℚ x) :
    ∀ a : I → ℝ, (∑ i, (a i : ℂ) • rationalToHolomorphic E M 1 (x i)) = 0 →
      ∀ i, a i = 0 := by
  intro a h i
  apply (Module.forall_dual_apply_eq_zero_iff ℚ (a i)).mp
  intro l
  have he := rationalRelation_of_realRelation E x a h l
  exact (Fintype.linearIndependent_iff.mp hx (fun j ↦ l (a j)) he i)

end ComplexGeometry
