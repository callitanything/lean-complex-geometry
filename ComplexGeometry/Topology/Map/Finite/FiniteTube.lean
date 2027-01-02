module

import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Finite maps and the enumeration of fibers on an open tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace

namespace ComplexGeometry

variable {D B : Type*} [TopologicalSpace D] [TopologicalSpace B]
  {q : D → B} (hq : Continuous q) (hc : IsClosedMap q)
  (hf : ∀ t, (q ⁻¹' {t}).Finite) (U : Opens B)

include hf in
theorem finite_fiber_tubeProjection (t : U) :
    (tubeProjection hq U ⁻¹' {t}).Finite := by
  apply ((hf t.val).preimage Subtype.val_injective.injOn).subset
  exact fun _ h ↦ congrArg Subtype.val (show tubeProjection hq U _ = t from h)

include hc hf in
theorem isClosedMap_tubeProjection_of_finite :
    IsClosedMap (tubeProjection hq U) := by
  have hpr := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hq,hc,fun t ↦ (hf t).isCompact⟩
  exact (isProperMap_tubeProjection hq hpr U).isClosedMap

theorem sum_tubeProjection_fiber {R : Type*} [AddCommMonoid R]
    (t : U) (S : Finset (fiberTube hq U)) (hs : ∀ y, y ∈ S ↔ tubeProjection hq U y = t)
    (T : Finset D) (ht : ∀ x, x ∈ T ↔ q x = t.val) (f : fiberTube hq U → R)
    (g : D → R) (he : ∀ y ∈ S, f y = g y.val) :
    ∑ y ∈ S, f y = ∑ x ∈ T, g x := by
  refine Finset.sum_bij (fun y _ ↦ y.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ he
  · exact fun y hy ↦ (ht y.val).mpr (congrArg Subtype.val ((hs y).mp hy))
  · intro x hx
    have hx' := (ht x).mp hx
    have hxu : x ∈ fiberTube hq U := by
      change q x ∈ U
      rw [hx']
      exact t.property
    exact ⟨⟨x,hxu⟩, (hs _).mpr (Subtype.ext hx'), rfl⟩

end ComplexGeometry
