module

import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.AnalyticSet.AnalyticComponents
import ComplexGeometry.AnalyticSet.AnalyticLoci
public import ComplexGeometry.LineBundle.Basic
import ComplexGeometry.AnalyticSet.AnalyticOperations

/-!
# Proportionality of sections from finitely many ratios on an irreducible set
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x : M} {i : ι} {L : LineCocycle E M ι}
  {s t : L.sections} {K : LineCocycle E M κ} {u v : K.sections} {C : Set M}

/-- No nonvanishing assumption on the section is needed. -/
theorem isAnalyticSubset_zeros (s : L.sections) : IsAnalyticSubset E {x | s.val x = 0} := by
  apply isAnalyticSubset_of_local_zero (F := ℂ) (isClosed_equal s 0)
  intro x _
  refine ⟨_, L.mem_sections_iff_at_index.mp s.property x, ?_⟩
  filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy
  exact (L.coeff_eq_zero_iff s.val hy).symm

/-- A finite image away from two proper analytic subsets suffices.
The conclusion is an equality at every point, including zeros of the denominator. -/
theorem proportional_on_irreducible_of_finite_ratios (hC : IsIrreducibleAnalyticSubset E C)
    (ht : ∃ x ∈ C, t.val x ≠ 0) (hv : ∃ x ∈ C, v.val x ≠ 0)
    {Z : Set ℂ} (hZ : Z.Finite)
    (hr : ∀ x ∈ C, t.val x ≠ 0 → v.val x ≠ 0 → u.val x / v.val x ∈ Z) :
    ∃ c : ℂ, ∀ x ∈ C, u.val x = c * v.val x := by
  let A := fun c : ℂ ↦ {x | (u - c • v).val x = 0}
  have hA (c : ℂ) (_ : c ∈ Z) : IsAnalyticSubset E (A c) := isAnalyticSubset_zeros _
  have hcov : C ⊆ ({x | t.val x = 0} ∪ {x | v.val x = 0}) ∪ ⋃ c ∈ Z, A c := by
    intro x hx
    by_cases hx₁ : t.val x = 0
    · exact Or.inl (Or.inl hx₁)
    by_cases hx₂ : v.val x = 0
    · exact Or.inl (Or.inr hx₂)
    refine Or.inr (mem_iUnion₂.mpr ⟨_, hr x hx hx₁ hx₂, ?_⟩)
    change u.val x - u.val x / v.val x * v.val x = 0
    rw [div_mul_cancel₀ _ hx₂, sub_self]
  rcases hC.subset_or_subset ((isAnalyticSubset_zeros t).union (isAnalyticSubset_zeros v))
    (isAnalyticSubset_biUnion_finite hZ hA) hcov with h | h
  · obtain ⟨x, hx, htx⟩ := ht
    obtain ⟨y, hy, hvy⟩ := hv
    rcases hC.subset_or_subset (isAnalyticSubset_zeros t) (isAnalyticSubset_zeros v) h with H | H
    · exact (htx (H hx)).elim
    · exact (hvy (H hy)).elim
  · obtain ⟨c, _, hc⟩ := hC.exists_subset_of_finite_cover hZ hA h
    exact ⟨c, fun _ hx ↦ sub_eq_zero.mp (hc hx)⟩

end LineCocycle

end ComplexGeometry
