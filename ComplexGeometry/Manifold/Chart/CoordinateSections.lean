module

import ComplexGeometry.Manifold.Chart.ChartFunctions
public import ComplexGeometry.Manifold.Canonical.Coordinates.ChartFrame
public import ComplexGeometry.Manifold.Function.Basic

/-!
# Holomorphic sections on a chart after a linear change of coordinates
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {M : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (l : E ≃L[ℂ] F) {p : M} {U : Opens M}

/-- A function analytic in coordinates induces a section on the chart. -/
theorem exists_section_of_analytic_on_chart (h : U ≤ chartOpen E p)
    (g : F → ℂ) (hg : ∀ x ∈ U, AnalyticAt ℂ g (l (chartAt E p x))) :
    ∃ s : HolomorphicFunction E U, ∀ x : U, s x = g (l (chartAt E p x)) := by
  have hd (x : U) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E p) x.val :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (h x.2)
  refine ⟨⟨fun x ↦ g (l (chartAt E p x)), fun x ↦ ?_⟩, fun _ ↦ rfl⟩
  apply (contMDiffAt_subtype_iff (f := g ∘ l ∘ chartAt E p)).mpr
  exact ((hg x x.2).contDiffAt.contMDiffAt).comp x.val
    ((l.contDiff.contMDiff.contMDiffAt).comp x.val (hd x))

variable [FiniteDimensional ℂ E]

/-- A section has an analytic representative in the chosen coordinates
at each point of a smaller open, with no extension across its boundary. -/
theorem exists_analytic_on_chart_of_section (h : U ≤ chartOpen E p)
    (s : HolomorphicFunction E U) (x : U) :
    ∃ g : F → ℂ, AnalyticAt ℂ g (l (chartAt E p x)) ∧
      ∀ y : U, s y = g (l (chartAt E p y)) := by
  obtain ⟨f,he,hf⟩ := exists_local_representative s
  have ha := (analyticAt_symm_chart_iff (E := E) p
    (show x.val ∈ (chartAt E p).source from h x.2)).mpr (hf x x.2)
  refine ⟨f ∘ (chartAt E p).symm ∘ l.symm, ha.comp_of_eq
    (l.symm.toContinuousLinearMap.analyticAt _) (l.symm_apply_apply _), ?_⟩
  intro y
  simp only [comp_apply, l.symm_apply_apply, (chartAt E p).left_inv (h y.2), he]

end ComplexGeometry
