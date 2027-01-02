module

import ComplexGeometry.Manifold.Flow.Global.OrbitLattice
public import ComplexGeometry.Manifold.Embedding.EmbeddedAtlas
public import ComplexGeometry.Manifold.Flow.Global.Basic
public import ComplexGeometry.Topology.Lattice.TranslationPeriods
import ComplexGeometry.Manifold.Flow.Global.FiberFlowAction
import ComplexGeometry.Manifold.Flow.Global.TransitiveFiberFlow

/-!
# The common periods of a flow on a connected fiber
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B : Type*}

/-- Times which are periods of every orbit on the fiber. On the empty
fiber this is the whole space, so the lattice result uses a point. -/
def timePeriods (p : X → B) (F : ℂ → X → X) (b : B) : Submodule ℤ ℂ :=
  ⨅ x : ↥(p ⁻¹' {b}), translationPeriods (fun t ↦ F t x.val)

theorem mem_timePeriods {t : ℂ} {p : X → B} {F : ℂ → X → X} {b : B} :
    t ∈ timePeriods p F b ↔ ∀ x, p x = b → Periodic (fun z ↦ F z x) t := by
  rw [timePeriods,Submodule.mem_iInf]
  exact ⟨fun h x hx ↦ h ⟨x,hx⟩,fun h x ↦ h x.val x.property⟩

namespace IsEntireFiberFlow

variable [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {V : X → E}
  {p : X → B} {F : ℂ → X → X} {U : Set B} {b : B}
  (hF : IsEntireFiberFlow p V U F) (hb : b ∈ U)

include hF hb

theorem mem_timePeriods_iff_all {t : ℂ} :
    t ∈ timePeriods p F b ↔ ∀ x, p x = b → F t x = x := by
  rw [mem_timePeriods]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦
    hF.mem_periods_iff (x := x) (hx ▸ hb)

variable (A : EmbeddedAtlas ℂ E (p ⁻¹' {b})) (hn : ∀ x, p x = b → V x ≠ 0)
  (hc : IsPreconnected (p ⁻¹' {b}))

include A hn hc

theorem timePeriods_eq {x : X} (hx : p x = b) :
    timePeriods p F b = translationPeriods (fun t ↦ F t x) := by
  apply le_antisymm (iInf_le (fun y : ↥(p ⁻¹' {b}) ↦
    translationPeriods (fun t ↦ F t y.val)) ⟨x,hx⟩)
  exact le_iInf fun y ↦ (hF.periods_eq hb A hn hc hx y.property).le

theorem mem_timePeriods_iff {x : X} (hx : p x = b) {t : ℂ} :
    t ∈ timePeriods p F b ↔ F t x = x := by
  rw [hF.timePeriods_eq hb A hn hc hx]
  exact hF.mem_periods_iff (hx ▸ hb)

theorem timePeriods_lattice [CompactSpace ↥(p ⁻¹' {b})] {x : X} (hx : p x = b) :
    ∃ _ : DiscreteTopology (timePeriods p F b), IsZLattice ℝ (timePeriods p F b) := by
  rw [hF.timePeriods_eq hb A hn hc hx]
  let hd := hF.discrete_periods hb A hn hx
  exact ⟨hd,hF.isZLattice_periods hb A hn hc hx⟩

end IsEntireFiberFlow

end ComplexGeometry
