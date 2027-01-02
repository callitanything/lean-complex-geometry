module

public import ComplexGeometry.LineBundle.Canonical.Basic
import ComplexGeometry.Manifold.Canonical.Section.PowerLocal

/-!
# The canonical line on an open subset in the inherited atlas
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

theorem canonicalLine_restrict_sections (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M] (U : Opens M) :
    (canonicalLine E M).sectionsOn U = (canonicalLine E U).sections := by
  ext f
  rw [LineCocycle.mem_sections_iff_at_index, LineCocycle.mem_sections_iff_at_index]
  constructor
  · intro h x
    apply (h x).congr_of_eventuallyEq
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    change transition E y x y * f y = transition E y.val x.val y.val * f y
    rw [transition_subtypeVal hy]
  · intro h x
    apply (h x).congr_of_eventuallyEq
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    change transition E y.val x.val y.val * f y = transition E y x y * f y
    rw [transition_subtypeVal hy]

/-- Both directions preserve the stored scalar coefficient. -/
@[expose] def canonicalOpenEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M] (U : Opens M) :
    (canonicalLine E M).sectionsOn U ≃ₗ[ℂ] (canonicalLine E U).sections where
  toFun s := ⟨s.val, (canonicalLine_restrict_sections E U) ▸ s.property⟩
  invFun s := ⟨s.val, (canonicalLine_restrict_sections E U).symm ▸ s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

/-- The comparison with the canonical line on an open submanifold preserves section values. -/
@[simp]
theorem canonicalOpenEquiv_apply (U : Opens M) (s : (canonicalLine E M).sectionsOn U) (x : U) :
    (canonicalOpenEquiv E U s).val x = s.val x := rfl

/-- The inverse comparison preserves section values. -/
@[simp]
theorem canonicalOpenEquiv_symm_apply (U : Opens M) (s : (canonicalLine E U).sections) (x : U) :
    ((canonicalOpenEquiv E U).symm s).val x = s.val x := rfl

end ComplexGeometry
