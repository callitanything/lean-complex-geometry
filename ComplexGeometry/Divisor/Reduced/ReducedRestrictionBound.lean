module

import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Curve.Point.Kernel
import ComplexGeometry.LineBundle.Bundle
public import ComplexGeometry.Divisor.Reduced.ReducedSection
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Loss of sections along a reduced hypersurface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι : Type u} {A : LineCocycle E X ι} {s : A.sections}
  {κ : Type*} (M : LineCocycle E X κ) {Z : Set X}

namespace LineCocycle

/-- When the ratios of sections are constant on the support, evaluation at
one well-chosen point detects divisibility by the reduced equation. -/
theorem IsReducedSection.finrank_le_of_proportional (hs : A.IsReducedSection s Z)
    (h : ∀ v : M.sections, (∃ x ∈ Z, v.val x ≠ 0) →
      ∀ u : M.sections, ∃ c : ℂ, ∀ x ∈ Z, u.val x = c * v.val x) :
    finrank ℂ M.sections ≤ finrank ℂ (A.homLine M).sections + 1 := by
  have aux : ∃ e : M.sections →ₗ[ℂ] ℂ, ∀ u, e u = 0 → DividesSection s u := by
    by_cases hv : ∃ v : M.sections, ∃ x ∈ Z, v.val x ≠ 0
    · obtain ⟨v, x, hx, hv⟩ := hv
      refine ⟨(LinearMap.proj x).comp M.sections.subtype, fun u hu ↦
        hs.dividesSection_iff.mpr ?_⟩
      obtain ⟨c, hc⟩ := h v ⟨x, hx, hv⟩ u
      change u.val x = 0 at hu
      have hc0 : c = 0 := (mul_eq_zero.mp ((hc x hx).symm.trans hu)).resolve_right hv
      intro y hy
      rw [hc y hy, hc0, zero_mul]
    · push Not at hv
      exact ⟨0, fun u _ ↦ hs.dividesSection_iff.mpr (hv u)⟩
  obtain ⟨e, he⟩ := aux
  let T := (contractSection s M).mapSections.restrictScalars ℂ
  have hk : e.ker ≤ T.range := by
    intro u hu
    obtain ⟨a, ha⟩ := he u hu
    refine ⟨a, ?_⟩
    change (contractSection s M).mapSections a = u
    refine Eq.trans ?_ ha
    apply Subtype.ext
    funext x
    rw [Hom.mapSections_apply, contractSection_apply, Hom.mapSections_apply, mul_comm]
  let := M.finiteDimensional_sections
  let := (A.homLine M).finiteDimensional_sections
  have hle := (Submodule.finrank_mono hk).trans (LinearMap.finrank_range_le T)
  have hr := e.range.finrank_le
  rw [finrank_self] at hr
  have := e.finrank_range_add_finrank_ker
  omega

end LineCocycle

end ComplexGeometry
