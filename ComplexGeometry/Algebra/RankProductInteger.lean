module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Prod

/-!
# Adjoining one integral summand without a freeness hypothesis
-/

@[expose] public noncomputable section

universe u

namespace ComplexGeometry

open Module

theorem rank_prod_of_domain {R M N : Type u} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Module.rank R (M × N) = Module.rank R M + Module.rank R N := by
  let p := LinearMap.fst R M N
  let j := LinearMap.inr R M N
  have hp := (p.quotKerEquivOfSurjective LinearMap.fst_surjective).rank_eq
  have hj := (LinearEquiv.ofInjective j LinearMap.inr_injective).rank_eq
  have hk : LinearMap.ker p = LinearMap.range j := LinearMap.ker_fst _ _ _
  rw [← rank_quotient_add_rank_of_isDomain (LinearMap.ker p),hp,hk,hj]

end ComplexGeometry
