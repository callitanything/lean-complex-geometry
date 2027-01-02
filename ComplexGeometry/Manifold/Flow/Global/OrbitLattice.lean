module

import ComplexGeometry.Manifold.Flow.Global.TransitiveFiberFlow
import ComplexGeometry.Topology.Lattice.CompactTranslationPeriods
public import ComplexGeometry.Manifold.Embedding.EmbeddedAtlas
public import ComplexGeometry.Manifold.Flow.Global.Basic
public import ComplexGeometry.Topology.Lattice.TranslationPeriods
import ComplexGeometry.Manifold.Flow.Global.FiberFlowAction

/-!
# The full lattice of return times on a compact connected fiber
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEntireFiberFlow

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B : Type*} {p : X → B} {V : X → E} {F G : ℂ → X → X} {x : X} {t : ℂ}
  {U : Set B}
  {b : B} (hF : IsEntireFiberFlow p V U F) (hb : b ∈ U)
  (A : EmbeddedAtlas ℂ E (p ⁻¹' {b})) (hn : ∀ x, p x = b → V x ≠ 0)

include hF hb A hn

theorem discrete_periods {x : X} (hx : p x = b) :
    DiscreteTopology (translationPeriods (fun t ↦ F t x)) := by
  let y : ↥(p ⁻¹' {b}) := ⟨x,hx⟩
  let := A.chartedSpace
  change DiscreteTopology (translationPeriods (fun t ↦ F t y.val))
  rw [← hF.periods_orbit hb y]
  exact discrete_translationPeriods (hF.local_orbit hb A hn y).isLocalHomeomorph

theorem span_periods [CompactSpace ↥(p ⁻¹' {b})]
    (hc : IsPreconnected (p ⁻¹' {b})) {x : X} (hx : p x = b) :
    Submodule.span ℝ (translationPeriods (fun t ↦ F t x) : Set ℂ) = ⊤ := by
  let y : ↥(p ⁻¹' {b}) := ⟨x,hx⟩
  let := A.chartedSpace
  change Submodule.span ℝ (translationPeriods (fun t ↦ F t y.val) : Set ℂ) = ⊤
  rw [← hF.periods_orbit hb y]
  have hl := (hF.local_orbit hb A hn y).isLocalHomeomorph
  refine span_translationPeriods_eq_top
    (hl.isOpenMap.isQuotientMap hl.continuous (hF.surjective_orbit hb A hn hc y)) ?_
  intro t s he
  rw [hF.periods_orbit hb y]
  exact (hF.sub_mem_periods_iff (x := x) (hx ▸ hb)).mpr (congrArg Subtype.val he)

theorem isZLattice_periods [CompactSpace ↥(p ⁻¹' {b})]
    (hc : IsPreconnected (p ⁻¹' {b})) {x : X} (hx : p x = b)
    [DiscreteTopology (translationPeriods (fun t ↦ F t x))] :
    IsZLattice ℝ (translationPeriods (fun t ↦ F t x)) :=
  ⟨hF.span_periods hb A hn hc hx⟩

end ComplexGeometry.IsEntireFiberFlow
