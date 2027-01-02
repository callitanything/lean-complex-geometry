module

import ComplexGeometry.Topology.Cohomology.Rational.RationalKernel
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap

/-!
# Betti numbers of a surjection with a finite family of kernel generators
-/

@[expose] public noncomputable section

open Module Function Set
open scoped Topology

namespace ComplexGeometry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X,Y)) (n : ℕ) {J : Type*} [Finite J]

/-- The generators need only be independent after passage to rational
coefficients. No ambient finite generation assumption is needed. -/
theorem bettiNumber_eq_add_of_independent_kernel
    (hs : Surjective (IntegralHomology.map f n))
    (u : J → IntegralHomology X n)
    (hk : (IntegralHomology.map f n).toAddMonoidHom.ker = AddSubgroup.closure (range u))
    (hi : LinearIndependent ℚ (fun j ↦ IntegralHomology.toRational X n (u j))) :
    bettiNumber X n = bettiNumber Y n + (Nat.card J : ℕ∞) := by
  have hr := LinearMap.rank_range_add_rank_ker (RationalHomology.map f n)
  rw [LinearMap.range_eq_top.mpr (RationalHomology.surjective_map f n hs),
    rank_top,RationalHomology.ker_map_eq_span f n hk,← range_comp] at hr
  have hh := congrArg Cardinal.toENat hr
  have hc := congrArg Cardinal.toENat (Module.Basis.span hi).mk_eq_rank
  rw [map_add] at hh
  rw [bettiNumber_eq_rank_rational,bettiNumber_eq_rank_rational,← hh]
  congr 1
  simpa only [Function.comp_def,Cardinal.toENat_lift,Cardinal.toENat_mk,ENat.card_eq_coe_natCard] using hc.symm

end ComplexGeometry
