module

import ComplexGeometry.Manifold.Canonical.Descent.StandardVolume
public import ComplexGeometry.Manifold.Canonical.Section.Power
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Manifold.Canonical.Coordinates.Transition

/-!
# Local tests for sections of canonical powers

Regularity can be checked in a separate chart at each point, or on any open
cover. In an open subset of the model space the stored values are themselves
holomorphic. This simplification is specific to the chosen atlas.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {U : Opens M} {p q x : U} {m : ℤ} {f : M → ℂ}

omit [IsManifold 𝓘(ℂ, E) ∞ M] [NormedSpace ℂ E] in
theorem mem_chart_source_subtype_iff :
    x ∈ (chartAt E p).source ↔ x.val ∈ (chartAt E p.val).source := by
  rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
  rfl

theorem transition_subtypeVal (hq : x ∈ (chartAt E q).source) :
    transition E p q x = transition E p.val q.val x.val := by
  have hxq : x.val ∈ (chartAt E q.val).source := mem_chart_source_subtype_iff.mp hq
  let e := chartAt E q.val
  have ht : (e.subtypeRestr ⟨q⟩).target ∈ 𝓝 (e x.val) :=
    (e.subtypeRestr ⟨q⟩).open_target.mem_nhds (e.map_subtype_source ⟨q⟩ hxq)
  have he := (Filter.eventuallyEq_of_mem ht (e.subtypeRestr_symm_eqOn ⟨q⟩)).fun_comp
    (chartAt E p.val)
  unfold transition
  rw [tangentCoordChange_def, tangentCoordChange_def, modelWithCornersSelf_coe,
    range_id, fderivWithin_univ, fderivWithin_univ]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, id_comp, comp_id]
  have hx : chartAt E q x = chartAt E q.val x.val := rfl
  rw [hx]
  congr 1
  exact congrArg ContinuousLinearMap.toLinearMap he.fderiv_eq.symm

theorem powerCoeff_subtypeVal (hp : x ∈ (chartAt E p).source) (m : ℤ) (f : M → ℂ) :
    powerCoeff E m (f ∘ Subtype.val) p x = powerCoeff E m f p.val x.val := by
  unfold powerCoeff
  rw [transition_subtypeVal hp]
  rfl

theorem transition_modelOpen {U : Opens E} (p q x : U) : transition E p q x = 1 := by
  rw [transition_subtypeVal (mem_chart_source_subtype_iff.mpr (by simp))]
  exact transition_model p.val q.val x.val

theorem mem_canonicalPower_modelOpen_iff {U : Opens E} {f : U → ℂ} :
    f ∈ canonicalPower E U m ↔ ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f := by
  have hc : ∀ p, powerCoeff E m f p = f := by
    intro p
    funext x
    simp [powerCoeff, transition_modelOpen]
  change (∀ p, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (powerCoeff E m f p) (chartAt E p).source) ↔ _
  simp only [hc]
  constructor
  · intro h x
    exact (h x x (mem_chart_source E x)).contMDiffAt
      ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  · intro h p
    exact h.contMDiffOn

variable [FiniteDimensional ℂ E]

theorem mem_canonicalPower_iff_at_self :
    f ∈ canonicalPower E M m ↔ ∀ p, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (powerCoeff E m f p) p := by
  constructor
  · intro h p
    exact (h p p (mem_chart_source E p)).contMDiffAt
      ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
  · intro h p x hx
    have hx' := mem_chart_source E x
    have ht := (contMDiffOn_transition_zpow (E := E) x p m x ⟨hx', hx⟩).contMDiffAt
      (((chartAt E x).open_source.inter (chartAt E p).open_source).mem_nhds ⟨hx', hx⟩)
    have hh := ht.mul (h x)
    apply ContMDiffAt.contMDiffWithinAt
    apply hh.congr_of_eventuallyEq
    filter_upwards [((chartAt E x).open_source.inter (chartAt E p).open_source).mem_nhds ⟨hx', hx⟩] with y hy
    exact powerCoeff_change m f hy.1 hy.2

/-- Locality over arbitrary open covers, including the empty cover of the empty manifold. -/
theorem mem_canonicalPower_of_locally
    (h : ∀ x, ∃ U : Opens M, x ∈ U ∧ f ∘ (Subtype.val : U → M) ∈ canonicalPower E U m) :
    f ∈ canonicalPower E M m := by
  rw [mem_canonicalPower_iff_at_self]
  intro x
  obtain ⟨U, hx, hf⟩ := h x
  let u : U := ⟨x, hx⟩
  have hu := (mem_canonicalPower_iff_at_self.mp hf) u
  have hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y : U ↦ powerCoeff E m f x y.val) u := by
    apply hu.congr_of_eventuallyEq
    filter_upwards [(chartAt E u).open_source.mem_nhds (mem_chart_source E u)] with y hy
    exact (powerCoeff_subtypeVal hy m f).symm
  exact contMDiffAt_subtype_iff.mp hh

end ComplexGeometry
