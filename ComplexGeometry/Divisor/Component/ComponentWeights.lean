module

public import ComplexGeometry.LineBundle.Picard.Basic

/-!
# Sums and products after adding one component
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace PicardGroup

variable {I G : Type*} [Fintype I] [CommMonoid G]
  {v w : I → ℕ} {j : I} [DecidableEq I]
  (h : ∀ i, w i = v i + if i = j then 1 else 0)

include h

theorem sum_component_weights : ∑ i, w i = (∑ i, v i) + 1 := by
  simp_rw [h, Finset.sum_add_distrib]
  simp

theorem prod_component_weights (a : I → G) :
    ∏ i, a i ^ w i = (∏ i, a i ^ v i) * a j := by
  simp_rw [h, pow_add, Finset.prod_mul_distrib]
  simp

end PicardGroup

end ComplexGeometry
