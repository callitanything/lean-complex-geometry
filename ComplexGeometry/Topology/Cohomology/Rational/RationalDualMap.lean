module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Surjectivity in cohomology and injectivity in homology over the rationals
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

namespace RationalCohomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem surjective_iff_dual (f : C(X, Y)) (n : ℕ) :
    Surjective (pullback f n) ↔ Surjective (RationalHomology.map f n).dualMap := by
  constructor
  · intro h v
    obtain ⟨x, hx⟩ := h ((periods X n).symm v)
    refine ⟨periods Y n x, ?_⟩
    have he := periods_pullback f x
    rw [hx, LinearEquiv.apply_symm_apply] at he
    exact he.symm
  · intro h x
    obtain ⟨v, hv⟩ := h (periods X n x)
    refine ⟨(periods Y n).symm v, ?_⟩
    apply (periods X n).injective
    rw [periods_pullback, LinearEquiv.apply_symm_apply]
    exact hv

private theorem injective_iff_dual (f : C(X, Y)) (n : ℕ) :
    Injective (pullback f n) ↔ Injective (RationalHomology.map f n).dualMap := by
  constructor
  · intro h x y he
    apply (periods Y n).symm.injective
    apply h
    apply (periods X n).injective
    rw [periods_pullback, periods_pullback, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact he
  · intro h x y he
    apply (periods Y n).injective
    apply h
    change (periods Y n x).comp (RationalHomology.map f n) =
      (periods Y n y).comp (RationalHomology.map f n)
    rw [← periods_pullback, ← periods_pullback, he]

theorem surjective_pullback_iff (f : C(X, Y)) (n : ℕ) :
    Surjective (pullback f n) ↔ Injective (RationalHomology.map f n) := by
  exact (surjective_iff_dual f n).trans LinearMap.dualMap_surjective_iff

theorem bijective_pullback_iff (f : C(X, Y)) (n : ℕ) :
    Bijective (pullback f n) ↔ Bijective (RationalHomology.map f n) := by
  change (Injective (pullback f n) ∧ Surjective (pullback f n)) ↔ _
  rw [injective_iff_dual, surjective_iff_dual]
  exact LinearMap.dualMap_bijective_iff

end RationalCohomology

end ComplexGeometry
