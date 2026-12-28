module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Kernels of homology maps over the rationals

Flat base change preserves the kernel even in the presence of torsion.
An integral generating set of this kernel therefore gives a rational
spanning set via the canonical map on chains.
-/

public section

open CategoryTheory AlgebraicTopology TensorProduct
open scoped ENat

namespace ComplexGeometry

namespace RationalHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ)

theorem ker_map_eq_baseChange :
    LinearMap.ker (map f n) =
      ((LinearMap.ker (IntegralHomology.map f n)).baseChange ℚ).map
        (rationalHomologyEquiv X n).toLinearMap := by
  let : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  let e := rationalHomologyEquiv X n
  ext x
  obtain ⟨v, rfl⟩ := e.surjective x
  simp only [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨v, ?_, rfl⟩
    rw [← LinearMap.ker_baseChange ℚ]
    change (IntegralHomology.map f n).baseChange ℚ v = 0
    apply (rationalHomologyEquiv Y n).injective
    rw [rationalHomologyEquiv_naturality, hx, map_zero]
  · rintro ⟨w, hw, he⟩
    have hv : w = v := e.injective he
    subst w
    rw [← LinearMap.ker_baseChange ℚ] at hw
    change (IntegralHomology.map f n).baseChange ℚ v = 0 at hw
    rw [← rationalHomologyEquiv_naturality, hw, map_zero]

theorem ker_map_eq_span {S : Set (IntegralHomology X n)}
    (h : (IntegralHomology.map f n).toAddMonoidHom.ker = AddSubgroup.closure S) :
    LinearMap.ker (map f n) = Submodule.span ℚ (IntegralHomology.toRational X n '' S) := by
  rw [ker_map_eq_baseChange]
  have hk : (IntegralHomology.map f n).ker = Submodule.span ℤ S := by
    apply le_antisymm
    · intro x hx
      have hx' : x ∈ AddSubgroup.closure S := by
        rw [← h]
        exact hx
      exact ((AddSubgroup.closure_le (Submodule.span ℤ S).toAddSubgroup).mpr Submodule.subset_span) hx'
    · apply Submodule.span_le.mpr
      intro x hx
      change x ∈ (IntegralHomology.map f n).toAddMonoidHom.ker
      rw [h]
      exact AddSubgroup.subset_closure hx
  rw [hk, Submodule.baseChange_span, Submodule.map_span]
  congr 1
  simp only [Set.image_image]
  rfl

theorem surjective_map (h : Function.Surjective (IntegralHomology.map f n)) :
    Function.Surjective (map f n) := by
  intro y
  obtain ⟨v, rfl⟩ := (rationalHomologyEquiv Y n).surjective y
  obtain ⟨w, hw⟩ := LinearMap.baseChange_surjective ℚ h v
  refine ⟨rationalHomologyEquiv X n w, ?_⟩
  rw [← rationalHomologyEquiv_naturality, hw]

theorem span_eq_top_of_bettiNumber_eq_zero (hb : bettiNumber Y n = 0)
    {S : Set (IntegralHomology X n)}
    (h : (IntegralHomology.map f n).toAddMonoidHom.ker = AddSubgroup.closure S) :
    Submodule.span ℚ (IntegralHomology.toRational X n '' S) = ⊤ := by
  rw [← ker_map_eq_span f n h, LinearMap.ker_eq_top]
  have hr : Module.rank ℚ (RationalHomology Y n) = 0 :=
    Cardinal.toENat_eq_zero.mp ((bettiNumber_eq_rank_rational Y n).symm.trans hb)
  let : Subsingleton (RationalHomology Y n) := (rank_zero_iff).mp hr
  ext x
  exact Subsingleton.elim _ _

end RationalHomology

end ComplexGeometry
