module

import ComplexGeometry.Manifold.Canonical.Section.Pullback
public import ComplexGeometry.Manifold.Canonical.Section.Power
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Holomorphic transition functions of the canonical powers

On an overlap of two fixed charts the transition determinant is holomorphic and
nonzero. This permits negative as well as positive powers.
-/

public section

open Set
open IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Holomorphicity in the manifold variable on the overlap of the two chart domains. -/
theorem contMDiffOn_transition (p q : M) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (transition E p q)
      ((chartAt E p).source ∩ (chartAt E q).source) := by
  intro x hx
  have hq : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E q) x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas q) hx.2
  have hqs : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E q).symm (chartAt E q x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas q)
      ((chartAt E q).map_source hx.2)
  have hpq : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞
      (chartAt E p ∘ (chartAt E q).symm) (chartAt E q x) :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hx.1).comp_of_eq
      hqs ((chartAt E q).left_inv hx.2)
  have h := (contMDiffAt_jacobian hpq).comp x hq
  have he : transition E p q = jacobian (chartAt E p ∘ (chartAt E q).symm) ∘ chartAt E q := by
    funext y
    unfold transition jacobian
    rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  rw [he]
  exact h.contMDiffWithinAt

/-- Transition functions of every integral power, including dual powers. -/
theorem contMDiffOn_transition_zpow (p q : M) (m : ℤ) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x ↦ transition E p q x ^ m)
      ((chartAt E p).source ∩ (chartAt E q).source) := by
  cases m with
  | ofNat n =>
      simpa using (contMDiffOn_transition (E := E) p q).pow n
  | negSucc n =>
      simpa [zpow_negSucc] using
        ((contMDiffOn_transition (E := E) p q).pow (n + 1)).inv₀
          (fun x hx ↦ pow_ne_zero _ (transition_ne_zero hx.1 hx.2))

end ComplexGeometry
