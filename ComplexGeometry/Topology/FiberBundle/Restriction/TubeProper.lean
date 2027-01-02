module

public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Proper projections and connected tubes
-/

public section

open Function Set TopologicalSpace

namespace ComplexGeometry

variable {M B : Type*} [TopologicalSpace M] [TopologicalSpace B]
  {p : M → B} (hp : Continuous p) {U : Opens B}

theorem isProperMap_tubeProjection (hpr : IsProperMap p) (U : Opens B) :
    IsProperMap (tubeProjection hp U) := by
  exact hpr.restrictPreimage U

theorem surjective_tubeProjection (hs : Surjective p) (U : Opens B) :
    Surjective (tubeProjection hp U) := by
  intro y
  obtain ⟨x, hx⟩ := hs y.val
  exact ⟨⟨x, by simp [hx]⟩, Subtype.ext hx⟩

theorem isConnected_fiber_tubeProjection (c : U) (hc : IsConnected (p ⁻¹' {c.val})) :
    IsConnected (tubeProjection hp U ⁻¹' {c}) := by
  have himage : (Subtype.val : fiberTube hp U → M) ''
      (tubeProjection hp U ⁻¹' {c}) = p ⁻¹' {c.val} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact congrArg Subtype.val hy
    · intro hx
      have hxU : p x ∈ U := by rw [hx]; exact c.property
      exact ⟨⟨x, hxU⟩, Subtype.ext hx, rfl⟩
  refine ⟨?_, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
  · obtain ⟨x, hx⟩ := hc.nonempty
    have hxU : p x ∈ U := by rw [hx]; exact c.property
    exact ⟨⟨x, hxU⟩, Subtype.ext hx⟩
  · change IsPreconnected ((Subtype.val : fiberTube hp U → M) ''
      (tubeProjection hp U ⁻¹' {c}))
    rw [himage]
    exact hc.isPreconnected

theorem connectedSpace_fiberTube (hpr : IsProperMap p)
    (hc : ∀ b, IsConnected (p ⁻¹' {b})) (hU : IsConnected (U : Set B)) :
    ConnectedSpace (fiberTube hp U) := by
  have hs : Surjective p := by
    intro y
    obtain ⟨x, hx⟩ := (hc y).nonempty
    exact ⟨x, hx⟩
  let q := tubeProjection hp U
  have hq := isProperMap_tubeProjection hp hpr U
  have hsur := surjective_tubeProjection hp hs U
  have hquot := hq.isClosedMap.isQuotientMap hq.continuous hsur
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hU
  have hconn := Topology.IsCoinducing.isConnected_preimage_of_isClosed
    (fun c : U ↦ isConnected_fiber_tubeProjection hp c (hc c.val))
    hquot.isCoinducing isClosed_univ (isConnected_univ : IsConnected (univ : Set U))
  have hh : IsConnected (univ : Set (fiberTube hp U)) := by simpa using hconn
  exact connectedSpace_iff_univ.mpr hh

end ComplexGeometry
