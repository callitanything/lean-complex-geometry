module

import ComplexGeometry.Manifold.Canonical.Section.PowerLocal
import ComplexGeometry.Manifold.Canonical.Coordinates.Transition
public import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# Local frames of each integral canonical power

The center of the ambient chart need not belong to the open on which
the frame is used. This matters when comparing frames on intersections.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

section ChartCover

variable (H : Type*) [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The domain of a preferred chart, as an open of the manifold. -/
def chartOpen (p : M) : Opens M := ⟨(chartAt H p).source, (chartAt H p).open_source⟩

@[simp]
theorem mem_chartOpen_self (p : M) : p ∈ chartOpen H p := by
  exact mem_chart_source H p

theorem iSup_chartOpen : (⨆ p : M, chartOpen H p) = ⊤ := by
  apply top_unique
  intro p _
  exact Opens.mem_iSup.mpr ⟨p, mem_chartOpen_self H p⟩

end ChartCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {U V : Opens M} {p q : M} {m : ℤ}

theorem chartPowerFrame_mem (h : U ≤ chartOpen E p) (m : ℤ) :
    (fun x : U ↦ transition E p x.val x.val ^ m) ∈ canonicalPower E U m := by
  intro q
  have hreg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞
      (fun x : U ↦ transition E p q.val x.val ^ m) (chartAt E q).source := by
    intro x hx
    have hxq := mem_chart_source_subtype_iff.mp hx
    have hxp : x.val ∈ (chartAt E p).source := h x.property
    have hcont := (contMDiffOn_transition_zpow (E := E) p q.val m x.val ⟨hxp, hxq⟩).contMDiffAt
      (((chartAt E p).open_source.inter (chartAt E q.val).open_source).mem_nhds ⟨hxp, hxq⟩)
    exact (hcont.comp x contMDiff_subtypeVal.contMDiffAt).contMDiffWithinAt
  apply hreg.congr
  intro x hx
  have hxq := mem_chart_source_subtype_iff.mp hx
  have hxp : x.val ∈ (chartAt E p).source := h x.property
  simp only [powerCoeff, transition_subtypeVal hx, ← mul_zpow]
  rw [← transition_comp hxp (mem_chart_source E x.val) hxq]

/-- The mth power of the volume element in the chart centered at `p`. -/
def chartPowerFrame (hp : U ≤ chartOpen E p) (m : ℤ) : canonicalPower E U m :=
  ⟨_, chartPowerFrame_mem hp m⟩

@[simp]
theorem chartPowerFrame_apply (hp : U ≤ chartOpen E p) (m : ℤ) (x : U) :
    (chartPowerFrame hp m).val x = transition E p x.val x.val ^ m := by
  rfl

theorem chartPowerFrame_ne_zero (hp : U ≤ chartOpen E p) (m : ℤ) (x : U) :
    (chartPowerFrame hp m).val x ≠ 0 := by
  exact zpow_ne_zero m (transition_ne_zero (hp x.property) (mem_chart_source E x.val))

theorem chartPowerFrame_change (hp : U ≤ chartOpen E p) (hq : U ≤ chartOpen E q)
    (m : ℤ) (x : U) :
    (chartPowerFrame hp m).val x =
      transition E p q x.val ^ m * (chartPowerFrame hq m).val x := by
  simp only [chartPowerFrame_apply, ← mul_zpow]
  simpa only [mul_comm] using congrArg (fun z : ℂ ↦ z ^ m)
    (transition_comp (hp x.property) (hq x.property) (mem_chart_source E x.val))

theorem chartPowerFrame_restrict (hp : U ≤ chartOpen E p) (h : V ≤ U) (m : ℤ) :
    canonicalPowerRestrict h m (chartPowerFrame hp m) = chartPowerFrame (h.trans hp) m := by
  rfl

/-- Recover the coefficient of a global section in the specified chart. -/
theorem div_chartPowerFrame (hp : U ≤ chartOpen E p) (s : canonicalPower E M m) (x : U) :
    s.val x.val / (chartPowerFrame hp m).val x = powerCoeff E m s.val p x.val := by
  simp only [chartPowerFrame_apply, powerCoeff]
  have ht := transition_comp (mem_chart_source E x.val) (hp x.property) (mem_chart_source E x.val)
  rw [transition_self (mem_chart_source E x.val)] at ht
  have hn : transition E p x.val x.val ≠ 0 := transition_ne_zero (hp x.property) (mem_chart_source E x.val)
  have he : transition E x.val p x.val ^ m * transition E p x.val x.val ^ m = 1 := by
    rw [← mul_zpow, mul_comm, ← ht, one_zpow]
  apply (div_eq_iff (zpow_ne_zero m hn)).2
  calc
    s.val x.val = 1 * s.val x.val := (one_mul _).symm
    _ = (transition E x.val p x.val ^ m * transition E p x.val x.val ^ m) * s.val x.val := by rw [he]
    _ = _ := by ring

end ComplexGeometry
