module

public import ComplexGeometry.Algebra.Period.RationalAction
import ComplexGeometry.Algebra.Period.KernelSplit
import ComplexGeometry.Algebra.Period.AreaBound
import Mathlib.Tactic.Positivity.Finset

/-!
# Uniform entry bounds for rational transformations preserving a period kernel
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.PeriodKernel

open Module
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {Q : I → I → ℚ}
  {A : (I → ℂ) →L[ℂ] (J → ℂ)}
  (hn : ∀ v, A v = 0 → v ≠ 0 → periodArea Q v ≠ 0)
  (hd : 2 * Fintype.card J ≤ Fintype.card I)

include hn hd in
theorem exists_bound_on_column (j : I) :
    ∃ C : ℝ, ∀ M : I → I → ℚ, (∀ z, A z = 0 → A (transform M z) = 0) →
      (∀ z, |periodArea Q (transform M z)| = |periodArea Q z|) →
      ∀ i, ‖(M i j : ℂ)‖ ≤ C := by
  classical
  obtain ⟨v,w,hv,hw,he⟩ := exists_kernel_conjugate_sum hn hd (Pi.single j 1)
  obtain ⟨C,hC⟩ := exists_level_bound hn v
  obtain ⟨D,hD⟩ := exists_level_bound hn w
  refine ⟨C + D,fun M hm ha i ↦ ?_⟩
  rw [← transform_single M i j, he, map_add, transform_conj, Pi.add_apply]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_conj]
  exact add_le_add
    ((norm_le_pi_norm _ i).trans (hC _ (hm v hv) (ha v)))
    ((norm_le_pi_norm _ i).trans (hD _ (hm w hw) (ha w)))

end ComplexGeometry.PeriodKernel
