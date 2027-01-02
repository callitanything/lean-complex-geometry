module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
public import ComplexGeometry.Divisor.NormalBundle.NormalProjection

/-!
# A linear criterion from tangent and normal images
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace ExceptionalNeighborhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem injective_of_normal_image (D : E →ₗ[ℂ] E) (L : E ≃ₗ[ℂ] E) (Q : E →ₗ[ℂ] ℂ)
    (t : ℂ →ₗ[ℂ] E) (hk : Q.ker = t.range) (ht : ∀ w, ∃ v, D v = L (t w))
    (hn : ∃ v, Q (L.symm (D v)) = 1) : Injective D := by
  obtain ⟨v,hv⟩ := hn
  apply LinearMap.injective_iff_surjective.mpr
  intro y
  let c := Q (L.symm y)
  have hz : L.symm y - c • L.symm (D v) ∈ t.range := by
    rw [← hk,LinearMap.mem_ker,map_sub,map_smul,hv,smul_eq_mul,mul_one]
    exact sub_self c
  obtain ⟨w,hw⟩ := hz
  obtain ⟨u,hu⟩ := ht w
  refine ⟨u + c • v,?_⟩
  rw [map_add,map_smul,hu,hw,map_sub,map_smul,L.apply_symm_apply,
    L.apply_symm_apply,sub_add_cancel]

end ExceptionalNeighborhood

end ComplexGeometry
