module

public import ComplexGeometry.Algebra.LinearMap.QuotientSquare

/-!
# The kernel on a quotient of a module with injective endomorphism
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {k A B C : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  {a : A →ₗ[k] A} {b : B →ₗ[k] B} {c : C →ₗ[k] C}
  {i : A →ₗ[k] B} {p : B →ₗ[k] C}
  (hi : i.comp a = b.comp i) (hp : p.comp b = c.comp p)

include hp in
/-- The snake map injects the remaining kernel into the first cokernel,
with image the kernel of the induced map between cokernels. -/
theorem exists_injective_quotient_boundary
    (he : Exact i p) (hi₀ : Injective i) (hp₀ : Surjective p) (hb : Injective b) :
    ∃ δ : LinearMap.ker c →ₗ[k] (A ⧸ a.range),
      Injective δ ∧ Exact δ (quotientMapOfSquare hi) := by
  have h0 : Exact (0 : B →ₗ[k] B) b := by
    rw [LinearMap.exact_iff,LinearMap.ker_eq_bot.mpr hb, LinearMap.range_zero]
  let δ := SnakeLemma.δ' a b c i p he i p he hi hp
    c.ker.subtype (LinearMap.exact_subtype_ker_map c)
    a.range.mkQ (LinearMap.exact_map_mkQ_range a) hp₀ hi₀
  refine ⟨δ, ?_, ?_⟩
  · have hex : Exact (0 : B →ₗ[k] c.ker) δ :=
      SnakeLemma.exact_δ'_right a b c i p he i p he hi hp 0 h0 _
        (LinearMap.exact_subtype_ker_map c) _ (LinearMap.exact_map_mkQ_range a)
        hp₀ hi₀ 0 (by simp) c.ker.subtype_injective
    exact (LinearMap.injective_iff_eq_zero_of_exact hex).mpr rfl
  · exact SnakeLemma.exact_δ'_left a b c i p he i p he hi hp _
      (LinearMap.exact_subtype_ker_map c) _ (LinearMap.exact_map_mkQ_range a)
      _ (LinearMap.exact_map_mkQ_range b) hp₀ hi₀ (quotientMapOfSquare hi)
      (LinearMap.ext (quotientMapOfSquare_mk hi)) a.range.mkQ_surjective

end ComplexGeometry
