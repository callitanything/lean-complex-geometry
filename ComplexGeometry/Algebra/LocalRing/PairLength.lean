module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Additivity of lengths under multiplication of one equation
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

open Module

namespace holomorphicGerms

variable {R : Type*} [CommRing R] (a b c : R)

/-- The kernel of multiplication by the second factor uses only cancellation
modulo the common equation. -/
theorem mul_mem_span_pair_iff (hc : ∀ z, a ∣ c * z → a ∣ z) (z : R) :
    c * z ∈ Ideal.span {a,b*c} ↔ z ∈ Ideal.span {a,b} := by
  rw [Ideal.mem_span_pair,Ideal.mem_span_pair]
  constructor
  · rintro ⟨p,q,h⟩
    have hd : a ∣ c * (z - q * b) := by
      refine ⟨p,?_⟩
      rw [mul_sub,← h]
      ring
    obtain ⟨v,hv⟩ := hc _ hd
    exact ⟨v,q,by rw [mul_comm v,← hv,sub_add_cancel]⟩
  · rintro ⟨p,q,rfl⟩
    exact ⟨p*c,q,by ring⟩

theorem finrank_quotient_pair_mul (k : Type*) [Field k] [Algebra k R]
    [FiniteDimensional k (R ⧸ Ideal.span {a,b*c})]
    (hc : ∀ z, a ∣ c * z → a ∣ z) :
    finrank k (R ⧸ Ideal.span {a,b*c}) =
      finrank k (R ⧸ Ideal.span {a,b}) + finrank k (R ⧸ Ideal.span {a,c}) := by
  let I : Ideal R := Ideal.span {a,b*c}
  let J : Ideal R := Ideal.span {a,c}
  let B : Ideal R := Ideal.span {a,b}
  let π := Ideal.Quotient.mkₐ k I
  let q := (Ideal.Quotient.mkₐ k B).toLinearMap
  have ij : I ≤ J := by
    intro z hz
    obtain ⟨p,r,rfl⟩ := Ideal.mem_span_pair.mp hz
    exact Ideal.mem_span_pair.mpr ⟨p,r*b,by ring⟩
  let d := (Ideal.Quotient.factorₐ k ij).toLinearMap
  let m := π.toLinearMap.comp (LinearMap.mul k R c)
  have hd : Surjective d := by
    intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective k J y
    exact ⟨π z,rfl⟩
  have hm : LinearMap.ker m = LinearMap.ker q := by
    ext z
    change Ideal.Quotient.mk I (c*z) = 0 ↔ Ideal.Quotient.mk B z = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem]
    exact mul_mem_span_pair_iff a b c hc z
  have he : LinearMap.ker d = LinearMap.range m := by
    ext y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective k I y
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    change Ideal.Quotient.mk J z = 0 ↔ ∃ v, π (c*v) = π z
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hz
      obtain ⟨p,r,rfl⟩ := Ideal.mem_span_pair.mp hz
      refine ⟨r,?_⟩
      have ha : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [map_add,map_mul π p,ha,mul_zero,zero_add,mul_comm c]
    · rintro ⟨v,hv⟩
      have hv' : Ideal.Quotient.mk J (c*v) = Ideal.Quotient.mk J z := congrArg d hv
      rw [← Ideal.Quotient.eq_zero_iff_mem,← hv']
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right v J (Ideal.subset_span (by simp)))
  let equiv := (m.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hm)).trans
    (q.quotKerEquivOfSurjective (Ideal.Quotient.mkₐ_surjective k B))
  have h := d.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hd,finrank_top,he,equiv.finrank_eq,add_comm] at h
  exact h.symm

end holomorphicGerms

end ComplexGeometry
