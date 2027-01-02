module

import ComplexGeometry.AnalyticSet.Meridian.Local.MeridianAnalyticOrder
public import ComplexGeometry.Divisor.Meridian.IntrinsicMeridians
import ComplexGeometry.LineBundle.Root.Presentation.Multiplicity
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Topology.Winding.Period
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# The positive meridian of a reduced root presentation winds with its multiplicity
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Singular

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ, E) ∞ M] {f : M → ℂ} (D : RootPresentation E f)
  {V : Opens M} {S : Set M} (g : C(V, ℂ)) (hg : ∀ x, g x ≠ 0)
  (he : ∀ x, g x = f x.val)

include he in
theorem winding_meridian (hr : D.IsReduced) {u : FirstHomology V}
    (hu : u ∈ componentMeridians E (f ⁻¹' {0}) V S) :
    Winding.periods g hg u = (D.multiplicity : ℤ) := by
  obtain ⟨d, hd, _, htrans, j, hj, rfl⟩ := hu
  have hord : analyticOrderAt (f ∘ d) 0 = D.multiplicity := by
    simpa only [curveOrderAt_model] using D.order_transverse hr htrans
  have hw : AnalyticAt ℂ (f ∘ d) 0 := by
    have hh := (analyticAt_symm_chart_iff (E := ℂ) (M := ℂ) 0 (mem_chart_source ℂ (0 : ℂ))).mpr
      (D.contMDiff.contMDiffAt.comp 0 htrans.1)
    simpa [chartAt_self_eq] using hh
  have ht : analyticOrderAt (f ∘ d) 0 ≠ ⊤ := by
    rw [hord]
    exact ENat.natCast_ne_top _
  have hval : ∀ z, g (j z) = (f ∘ d) z.val := by
    intro z
    rw [he, hj]
    rfl
  have hh := Winding.periods_meridian_eq_order g hg j hw ht hval
  rw [hh]
  simp [analyticOrderNatAt, hord]

end RootPresentation

end ComplexGeometry
