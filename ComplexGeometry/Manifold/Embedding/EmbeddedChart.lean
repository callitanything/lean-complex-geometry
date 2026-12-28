module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Holomorphic charts induced by maps on the ambient space

A chart of the subset has an inverse taking values in the ambient
manifold. The associated partial homeomorphism uses a default point only
to define its inverse outside the coordinate range.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable (F E : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Mutual inverses on an open piece of a subset and an open model set,
with a holomorphic extension of the forward map. -/
structure EmbeddedChart (S : Set M) where
  source : Set M
  target : Set F
  toFun : M → F
  invFun : F → M
  open_source : IsOpen source
  open_target : IsOpen target
  regular : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ toFun source
  regular_inv : ContMDiffOn 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ invFun target
  map_source : MapsTo toFun (source ∩ S) target
  map_target : MapsTo invFun target (source ∩ S)
  left_inv : LeftInvOn invFun toFun (source ∩ S)
  right_inv : RightInvOn invFun toFun target

variable {F E} {S : Set M}

namespace EmbeddedChart

variable (C : EmbeddedChart F E S) (a : S)

open scoped Classical in
def inverse (z : F) : S :=
  if h : z ∈ C.target then ⟨C.invFun z, (C.map_target h).2⟩ else a

theorem inverse_val {z : F} (hz : z ∈ C.target) :
    (C.inverse a z).val = C.invFun z := by
  simp [inverse, hz]

def chart : OpenPartialHomeomorph S F where
  source := Subtype.val ⁻¹' C.source
  target := C.target
  toFun := C.toFun ∘ Subtype.val
  invFun := C.inverse a
  map_source' := by
    intro x hx
    exact C.map_source ⟨hx, x.property⟩
  map_target' := by
    intro z hz
    change (C.inverse a z).val ∈ C.source
    rw [C.inverse_val a hz]
    exact (C.map_target hz).1
  left_inv' := by
    intro x hx
    apply Subtype.ext
    change (C.inverse a (C.toFun x.val)).val = x.val
    rw [C.inverse_val a (C.map_source ⟨hx, x.property⟩)]
    exact C.left_inv ⟨hx, x.property⟩
  right_inv' := by
    intro z hz
    change C.toFun (C.inverse a z).val = z
    rw [C.inverse_val a hz]
    exact C.right_inv hz
  open_source := by
    exact C.open_source.preimage continuous_subtypeVal
  open_target := C.open_target
  continuousOn_toFun := by
    exact C.regular.continuousOn.comp continuous_subtypeVal.continuousOn (fun _ hx ↦ hx)
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply C.regular_inv.continuousOn.congr
    intro z hz
    exact C.inverse_val a hz

@[simp]
theorem chart_apply (x : S) : C.chart a x = C.toFun x.val := by
  rfl

theorem chart_symm_val {z : F} (hz : z ∈ C.target) :
    ((C.chart a).symm z).val = C.invFun z := by
  exact C.inverse_val a hz

end EmbeddedChart

end ComplexGeometry
