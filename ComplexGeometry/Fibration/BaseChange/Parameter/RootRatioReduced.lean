module

public import ComplexGeometry.Fibration.BaseChange.Parameter.RootSectionRatio
import ComplexGeometry.AnalyticSet.Equation.ReducedPullback
import ComplexGeometry.AnalyticSet.Equation.ReducedQuotient
public import ComplexGeometry.Divisor.Reduced.ReducedSection
import ComplexGeometry.Divisor.Reduced.ReducedCartier

/-!
# The root coordinate cuts out the reduced preimage
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle.Root

variable {E : Type*} {M ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {n : ℕ} {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (v : L.sections)

theorem isReducedEquationAt_sectionRatio [IsManifold 𝓘(ℂ, E) ∞ M]
    {Z : Set M} (hv : L.IsReducedSection v Z) (r : L.Root s hn hs) :
    IsReducedEquationAt E (base ⁻¹' Z) (sectionRatio v) r := by
  let i := L.indexAt r.base
  have hi : r.base ∈ L.domain i := L.mem_domain r.base
  have hr := (hv i r.base hi).pullback (isLocalDiffeomorph_base r)
  have hd := hr.div_unit (contMDiffAt_coord hi) (coord_ne_zero r hi)
  apply hd.congr
  filter_upwards [(isLocalDiffeomorph_base r).contMDiffAt.continuousAt
    ((L.domain i).isOpen.mem_nhds hi)] with q hq
  have hn := L.factor_ne_zero (L.mem_domain q.base) hq
  change (L.factor (L.indexAt q.base) i q.base * v.val q.base) /
      (L.factor (L.indexAt q.base) i q.base * q.value) = v.val q.base / q.value
  exact mul_div_mul_left _ _ hn

end LineCocycle.Root

end ComplexGeometry
