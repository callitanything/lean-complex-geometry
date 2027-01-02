module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# A principal quotient of a product of algebras
-/

@[expose] public noncomputable section

open Function Module

namespace ComplexGeometry

variable (k : Type*) [Field k] {ι : Type*} {A : ι → Type*}
  [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] (f : ∀ i, A i)

/-- Taking the quotient by one element commutes with arbitrary products. -/
def principalQuotientPi :
    ((∀ i, A i) ⧸ Ideal.span {f}) ≃ₗ[k] (∀ i, (A i ⧸ Ideal.span {f i})) := by
  let q := (Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap
  let g : (∀ i, A i) →ₗ[k] (∀ i, (A i ⧸ Ideal.span {f i})) :=
    LinearMap.pi fun i ↦
      (Ideal.Quotient.mkₐ k (Ideal.span {f i})).toLinearMap.comp (LinearMap.proj i)
  have hg : Surjective g := by
    intro x
    choose y hy using fun i ↦ Ideal.Quotient.mkₐ_surjective k (Ideal.span {f i}) (x i)
    exact ⟨y,funext hy⟩
  have hk : LinearMap.ker q = LinearMap.ker g := by
    ext v
    change Ideal.Quotient.mk (Ideal.span {f}) v = 0 ↔ g v = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    constructor
    · rintro ⟨z,rfl⟩
      funext i
      apply (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {f i})).mpr
      exact Ideal.mem_span_singleton.mpr ⟨z i,rfl⟩
    · intro h
      have hd (i : ι) : f i ∣ v i :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h i))
      choose z hz using hd
      exact ⟨z,funext hz⟩
  exact ((q.quotKerEquivOfSurjective (Ideal.Quotient.mkₐ_surjective k _)).symm.trans
    (Submodule.quotEquivOfEq _ _ hk)).trans (g.quotKerEquivOfSurjective hg)

theorem finrank_principalQuotient_pi [Fintype ι]
    [∀ i, FiniteDimensional k (A i ⧸ Ideal.span {f i})] :
    finrank k ((∀ i, A i) ⧸ Ideal.span {f}) =
      ∑ i, finrank k (A i ⧸ Ideal.span {f i}) := by
  rw [(principalQuotientPi k f).finrank_eq,finrank_pi_fintype]

end ComplexGeometry
