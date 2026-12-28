module

public import Mathlib.Algebra.Exact.Basic

/-!
# Comparison of linear cokernels presented by exact sequences
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

variable {R U V W U' V' W' : Type*} [Ring R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U'] [Module R U'] [AddCommGroup V'] [Module R V'] [AddCommGroup W'] [Module R W']
  {f : U →ₗ[R] V} {g : V →ₗ[R] W} {f' : U' →ₗ[R] V'} {g' : V' →ₗ[R] W'}
  (h : Function.Exact f g) (h' : Function.Exact f' g') (hg : Surjective g) (hg' : Surjective g')
  (u : U ≃ₗ[R] U') (v : V ≃ₗ[R] V') (hc : ∀ x, v (f x) = f' (u x))

/-- Compare the last terms of two right exact sequences by isomorphisms
on the first two terms. -/
def linearCokernelEquiv : W ≃ₗ[R] W' := by
  have he : Function.Exact f (g'.comp v.toLinearMap) := by
    intro x
    change g' (v x) = 0 ↔ x ∈ Set.range f
    rw [h' (v x)]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := u.surjective y
      exact ⟨z,v.injective ((hc z).trans hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨u y,(hc y).symm⟩
  exact (h.linearEquivOfSurjective hg).symm.trans
    (he.linearEquivOfSurjective (hg'.comp v.surjective))

theorem linearCokernelEquiv_apply (x : V) :
    linearCokernelEquiv h h' hg hg' u v hc (g x) = g' (v x) := by
  unfold linearCokernelEquiv
  rw [LinearEquiv.trans_apply, h.linearEquivOfSurjective_symm_apply]
  rfl

end ComplexGeometry
