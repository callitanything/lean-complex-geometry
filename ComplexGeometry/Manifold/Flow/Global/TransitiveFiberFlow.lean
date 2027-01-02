module

public import ComplexGeometry.Manifold.Flow.Global.FiberOrbit
import ComplexGeometry.Manifold.Flow.Global.FiberFlowAction

/-!
# Transitivity on a connected fiber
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

theorem orbit_add (x : ↥(p ⁻¹' {b})) (s t : ℂ) :
    hF.orbit hb (hF.orbit hb x t) s = hF.orbit hb x (s + t) :=
  Subtype.ext (hF.add x.val (by rw [show p x.val = b from x.property]; exact hb) s t)

include hF hb A hn

theorem isOpen_range_orbit (x : ↥(p ⁻¹' {b})) : IsOpen (range (hF.orbit hb x)) := by
  let := A.chartedSpace
  exact (hF.local_orbit hb A hn x).isLocalHomeomorph.isOpenMap.isOpen_range

theorem isClopen_range_orbit (x : ↥(p ⁻¹' {b})) : IsClopen (range (hF.orbit hb x)) := by
  refine ⟨isOpen_compl_iff.mp ?_,hF.isOpen_range_orbit hb A hn x⟩
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hmem : y ∈ range (hF.orbit hb y) := ⟨0,hF.orbit_zero hb y⟩
  apply mem_of_superset ((hF.isOpen_range_orbit hb A hn y).mem_nhds hmem)
  rintro z ⟨s,rfl⟩ ⟨t,ht⟩
  apply hy
  refine ⟨-s + t,?_⟩
  rw [← hF.orbit_add,ht,hF.orbit_add,neg_add_cancel,hF.orbit_zero]

theorem surjective_orbit (hc : IsPreconnected (p ⁻¹' {b})) (x : ↥(p ⁻¹' {b})) :
    Surjective (hF.orbit hb x) := by
  let : PreconnectedSpace ↥(p ⁻¹' {b}) := isPreconnected_iff_preconnectedSpace.mp hc
  exact range_eq_univ.mp ((hF.isClopen_range_orbit hb A hn x).eq_univ (range_nonempty _))

theorem transitive (hc : IsPreconnected (p ⁻¹' {b})) {x y : X} (hx : p x = b) (hy : p y = b) :
    ∃ t, F t x = y := by
  obtain ⟨t,ht⟩ := hF.surjective_orbit hb A hn hc ⟨x,hx⟩ ⟨y,hy⟩
  exact ⟨t,congrArg Subtype.val ht⟩

theorem periods_eq (hc : IsPreconnected (p ⁻¹' {b})) {x y : X} (hx : p x = b) (hy : p y = b) :
    translationPeriods (fun z ↦ F z x) = translationPeriods (fun z ↦ F z y) := by
  obtain ⟨s,rfl⟩ := hF.transitive hb A hn hc hx hy
  exact (hF.periods_translate (x := x) (hx ▸ hb) s).symm

end ComplexGeometry.IsEntireFiberFlow
