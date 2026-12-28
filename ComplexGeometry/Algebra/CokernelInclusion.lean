module

public import Mathlib.Algebra.Exact.Basic

/-!
# Inclusion of a cokernel into a larger cokernel
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

variable {R U V W T P Q : Type*} [Ring R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup T] [Module R T] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  {f : U →ₗ[R] V} {g : V →ₗ[R] W} {k : V →ₗ[R] T}
  (h : Function.Exact f g) (hs : Surjective g) (hk : Function.Exact f k)

/-- Identify a cokernel with the image of another map with the same kernel. -/
def linearCokernelInclusion : W →ₗ[R] T :=
  ((LinearMap.range f).liftQ k (hk · |>.mpr)).comp
    (h.linearEquivOfSurjective hs).symm.toLinearMap

theorem linearCokernelInclusion_apply (x : V) :
    linearCokernelInclusion h hs hk (g x) = k x := by
  unfold linearCokernelInclusion
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h.linearEquivOfSurjective_symm_apply]
  rfl

theorem injective_linearCokernelInclusion : Injective (linearCokernelInclusion h hs hk) :=
  (LinearMap.injective_range_liftQ_of_exact hk).comp (h.linearEquivOfSurjective hs).symm.injective

variable {i : V →ₗ[R] P} {δ : P →ₗ[R] T} {q : T →ₗ[R] Q}

/-- Restrict the middle term of an exact pair along an injective map
through which the left map factors. -/
theorem exact_of_restrict_middle (hi : Injective i) (he : Function.Exact (i.comp f) δ) :
    Function.Exact f (δ.comp i) := by
  intro x
  change δ (i x) = 0 ↔ x ∈ Set.range f
  rw [he (i x)]
  exact ⟨fun ⟨u,hu⟩ ↦ ⟨u,hi hu⟩,fun ⟨u,hu⟩ ↦ ⟨u,congrArg i hu⟩⟩

theorem linearCokernelInclusion_exact (he : Function.Exact f (δ.comp i))
    (hd : Surjective δ) (hi : Function.Exact i (q.comp δ)) :
    Function.Exact (linearCokernelInclusion h hs he) q := by
  intro y
  constructor
  · intro hy
    obtain ⟨x,rfl⟩ := hd y
    obtain ⟨v,rfl⟩ := (hi x).mp hy
    exact ⟨g v,linearCokernelInclusion_apply h hs he v⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨v,rfl⟩ := hs z
    rw [linearCokernelInclusion_apply]
    exact (hi _).mpr ⟨v,rfl⟩

end ComplexGeometry
