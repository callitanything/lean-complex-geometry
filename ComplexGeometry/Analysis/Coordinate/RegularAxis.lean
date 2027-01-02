module

import ComplexGeometry.Analysis.ZeroSet.DirectionGerm
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SeveralComplexVariables.AnalyticGerm

/-!
# Coordinates adapted to a scalar germ

One can take a linear functional that is one on a regular direction
and use its kernel as the space of transverse parameters.
-/

public section

open Filter SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem exists_coordinates_of_direction {v : E} (hv : v ≠ 0) :
    ∃ (P : Submodule ℂ E) (e : (P × ℂ) ≃L[ℂ] E), ∀ z : ℂ, e (0, z) = z • v := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let P := LinearMap.ker φ
  let e : (P × ℂ) ≃ₗ[ℂ] E :=
    { toFun := fun p ↦ p.1.val + p.2 • v
      invFun := fun y ↦ (⟨y - (φ y) • v, by
        change φ (y - (φ y) • v) = 0
        simp [hφ]⟩, φ y)
      left_inv := by
        rintro ⟨p, z⟩
        have hp : φ p.val = 0 := p.property
        apply Prod.ext
        · apply Subtype.ext
          simp [hp, hφ]
        · simp [hp, hφ]
      right_inv := by
        intro y
        simp
      map_add' := by
        rintro ⟨p, z⟩ ⟨q, w⟩
        simp [add_smul, add_assoc, add_left_comm]
      map_smul' := by
        intro c p
        simp [smul_add, smul_smul] }
  refine ⟨P, e.toContinuousLinearEquiv, ?_⟩
  intro z
  simp [e]

theorem exists_regular_axis {f : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x)
    (h0 : f x = 0) (hn : ofAnalyticAt f hf ≠ 0) :
    ∃ (P : Submodule ℂ E) (e : (P × ℂ) ≃L[ℂ] E) (d : ℕ),
      analyticOrderAt (fun z : ℂ ↦ f (x + e (0, z))) 0 = d := by
  obtain ⟨v, hv⟩ := exists_line_ne_zero_of_germ hf hn
  have hv0 : v ≠ 0 := by
    intro hz
    apply hv
    subst v
    filter_upwards with z
    simp [h0]
  obtain ⟨P, e, he⟩ := exists_coordinates_of_direction hv0
  have hline : ¬ (fun z : ℂ ↦ f (x + e (0, z))) =ᶠ[𝓝 0] 0 := by
    simpa only [he] using hv
  have htop : analyticOrderAt (fun z : ℂ ↦ f (x + e (0, z))) 0 ≠ ⊤ := by
    intro hz
    exact hline (analyticOrderAt_eq_top.mp hz)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
  exact ⟨P, e, d, hd.symm⟩

end ComplexGeometry
