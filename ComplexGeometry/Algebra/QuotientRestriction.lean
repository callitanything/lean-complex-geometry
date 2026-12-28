module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Restricting a pair of equations to one hypersurface
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

namespace holomorphicGerms

variable {k R S : Type*} [CommSemiring k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] {f : R →ₐ[k] S}
  (hf : Surjective f) {a : R} (ha : ∀ u, f u = 0 ↔ a ∣ u) (b : R)

include ha hf in
theorem ker_quotient_restriction :
    Ideal.span {a,b} = RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span {f b})).comp f).toRingHom := by
  ext u
  rw [RingHom.mem_ker]
  change _ ↔ Ideal.Quotient.mk (Ideal.span {f b}) (f u) = 0
  rw [Ideal.mem_span_pair,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨p,q,rfl⟩
    refine ⟨f q,?_⟩
    rw [map_add,map_mul,map_mul,(ha a).mpr dvd_rfl,mul_zero,zero_add,mul_comm]
  · rintro ⟨v,hv⟩
    obtain ⟨q,rfl⟩ := hf v
    obtain ⟨p,hp⟩ := (ha (u - b*q)).mp (by rw [map_sub,map_mul,hv,sub_self])
    exact ⟨p,q,by rw [mul_comm p,mul_comm q,← hp,sub_add_cancel]⟩

/-- If the first equation generates the kernel of restriction, the intersection
algebra is the quotient by the restriction of the second equation. -/
def quotientRestriction :
    (R ⧸ Ideal.span {a,b}) ≃ₐ[k] S ⧸ Ideal.span {f b} :=
  let g := (Ideal.Quotient.mkₐ k (Ideal.span {f b})).comp f
  have hg : Surjective g := (Ideal.Quotient.mkₐ_surjective k (Ideal.span {f b})).comp hf
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := g) hg
  (Ideal.quotientEquivAlgOfEq k (ker_quotient_restriction hf ha b)).trans e

theorem quotientRestriction_mk (u : R) :
    quotientRestriction hf ha b (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk (Ideal.span {f b}) (f u) :=
  rfl

end holomorphicGerms

end ComplexGeometry
