module

public import ComplexGeometry.Algebra.LocalRing.FiniteDefectLength
public import ComplexGeometry.Algebra.LocalRing.PrincipalQuotientPi
public import ComplexGeometry.Curve.Germ.CurveGermOrder

/-!
# The sum of lengths on the smooth branches
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace holomorphicGerms

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {R : Type*} [CommRing R] [Algebra ℂ R]
  {ι : Type*} [Fintype ι] (b : ι → B)
  (j : R →ₐ[ℂ] (∀ c, ↥(holomorphicGerms ℂ (b c)))) (r t : R)

theorem finrank_pair_eq_sum_curveOrder
    (hj : ∀ u, j u = 0 ↔ r ∣ u) (ht : ∀ c, j t c ≠ 0)
    [FiniteDimensional ℂ ((∀ c, ↥(holomorphicGerms ℂ (b c))) ⧸ LinearMap.range j.toLinearMap)] :
    FiniteDimensional ℂ (R ⧸ Ideal.span {r,t}) ∧
      finrank ℂ (R ⧸ Ideal.span {r,t}) = ∑ c, (curveOrder (j t c)).toNat := by
  have hm : Injective (fun v ↦ j t * v) := by
    intro v w he
    funext c
    exact curve_mul_left_injective (ht c) (congrFun he c)
  have : ∀ c, FiniteDimensional ℂ (↥(holomorphicGerms ℂ (b c)) ⧸ Ideal.span {j t c}) :=
    fun c ↦ finiteDimensional_principal (ht c)
  have : FiniteDimensional ℂ ((∀ c, ↥(holomorphicGerms ℂ (b c))) ⧸ Ideal.span {j t}) :=
    (principalQuotientPi ℂ (j t)).symm.finiteDimensional
  obtain ⟨hd,he⟩ := finrank_pair_eq_of_finite_cokernel j r t hj hm
  refine ⟨hd,he.trans ?_⟩
  rw [finrank_principalQuotient_pi]
  exact Finset.sum_congr rfl (fun c _ ↦ finrank_principal (ht c))

end holomorphicGerms

end ComplexGeometry
