module

public import ComplexGeometry.Topology.PointReplacement.Basic
public import ComplexGeometry.Topology.Map.Connected.ProperTrace
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The projection of a point replacement

The projection is an isomorphism off the replaced point. Connectedness is
preserved when the inserted space is compact and connected.
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.PointReplacement

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {a : X} {U : Set X} {d : X → Y}

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem preimage_singleton_of_ne {b : X} (hb : b ≠ a) :
    (base : PointReplacement a U d → X) ⁻¹' {b} = {lift b} := by
  ext p
  change p.base = b ↔ p = lift b
  constructor
  · intro h
    subst b
    exact (lift_base hb).symm
  · rintro rfl
    rfl

variable (hU : IsOpen U) (hd : ∀ x ∈ U, x ≠ a → ContinuousAt d x)

include hU in
theorem isConnected_fiber [ConnectedSpace Y] (b : X) :
    IsConnected ((base : PointReplacement a U d → X) ⁻¹' {b}) := by
  by_cases h : b = a
  · rw [h, ← range_exceptional]
    exact isConnected_range (continuous_exceptional hU)
  · rw [preimage_singleton_of_ne h]
    exact isConnected_singleton

variable [T1Space X]

def away (hU : IsOpen U) (hd : ∀ x ∈ U, x ≠ a → ContinuousAt d x) :
    OpenPartialHomeomorph (PointReplacement a U d) X where
  toFun := base
  invFun := lift
  source := base ⁻¹' {a}ᶜ
  target := {a}ᶜ
  map_source' := fun _ h ↦ h
  map_target' := fun _ h ↦ h
  left_inv' := fun _ h ↦ lift_base h
  right_inv' := fun _ _ ↦ rfl
  open_source := isOpen_compl_singleton.preimage continuous_base
  open_target := isOpen_compl_singleton
  continuousOn_toFun := continuous_base.continuousOn
  continuousOn_invFun := fun x hx ↦
    (continuousAt_lift hU fun hu ↦ hd x hu hx).continuousWithinAt

include hU hd

theorem compactSpace [CompactSpace X] [CompactSpace Y] : CompactSpace (PointReplacement a U d) :=
  ⟨by simpa using (isProperMap_base hU hd).isCompact_preimage isCompact_univ⟩

theorem connectedSpace [ConnectedSpace X] [CompactSpace Y] [ConnectedSpace Y] :
    ConnectedSpace (PointReplacement a U d) := by
  apply connectedSpace_iff_univ.mpr
  simpa using isConnected_preimage_of_closedMap (isProperMap_base hU hd).isClosedMap
    isConnected_univ fun b _ ↦ isConnected_fiber hU b

end ComplexGeometry.PointReplacement
