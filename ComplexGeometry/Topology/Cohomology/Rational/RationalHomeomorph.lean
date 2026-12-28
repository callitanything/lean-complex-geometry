module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback

/-!
# Cohomology of homeomorphic spaces
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

namespace RationalCohomology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem pullback_comp_apply (f : C(X, Y)) (g : C(Y, Z)) {n : ℕ} (α : RationalCohomology Z n) :
    pullback f n (pullback g n α) = pullback (g.comp f) n α := by
  exact DFunLike.congr_fun (pullback_comp f g n) α

/-- Pullback by a homeomorphism and its inverse. -/
def homeomorphPullback (e : X ≃ₜ Y) (n : ℕ) :
    RationalCohomology Y n ≃ₗ[ℚ] RationalCohomology X n := by
  refine LinearEquiv.ofLinearMap (pullback e.toContinuousMap n)
    (pullback e.symm.toContinuousMap n) ?_ ?_
  · rw [pullback_comp]
    have he : e.symm.toContinuousMap.comp e.toContinuousMap = ContinuousMap.id X := by
      ext x
      exact e.symm_apply_apply x
    rw [he, pullback_id]
  · rw [pullback_comp]
    have he : e.toContinuousMap.comp e.symm.toContinuousMap = ContinuousMap.id Y := by
      ext y
      exact e.apply_symm_apply y
    rw [he, pullback_id]

theorem homeomorphPullback_apply (e : X ≃ₜ Y) {n : ℕ} (α : RationalCohomology Y n) :
    homeomorphPullback e n α = pullback e.toContinuousMap n α := by
  rfl

theorem homeomorphPullback_symm_apply (e : X ≃ₜ Y) {n : ℕ} (α : RationalCohomology X n) :
    (homeomorphPullback e n).symm α = pullback e.symm.toContinuousMap n α := by
  rfl

theorem injective_homeomorph_pullback (e : X ≃ₜ Y) (n : ℕ) :
    Injective (pullback e.toContinuousMap n) := by
  exact (homeomorphPullback e n).injective

end RationalCohomology

end ComplexGeometry
