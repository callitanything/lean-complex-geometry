module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Covers by two planes with contractible components of the intersection
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

/-- Two planes containing a specified point. A connected test space maps into
the intersection by a null-homotopic map, even when the intersection has several
components. -/
structure PlaneCover {B : Type} [TopologicalSpace B] (b : B) where
  U : Set B
  V : Set B
  open_U : IsOpen U
  open_V : IsOpen V
  cover : U ∪ V = univ
  mem_U : b ∈ U
  mem_V : b ∈ V
  left : ↥U ≃ₜ ℝ × ℝ
  right : ↥V ≃ₜ ℝ × ℝ
  contract : ∀ {K : Type} [TopologicalSpace K] [ConnectedSpace K]
    (f : C(K, ↥(U ∩ V))), ∃ y : ↥(U ∩ V), f.Homotopic (ContinuousMap.const _ y)

theorem PlaneCover.nonempty_of_homeomorph {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    (e : B ≃ₜ D) (b : B) (h : Nonempty (PlaneCover (e b))) : Nonempty (PlaneCover b) := by
  obtain ⟨C⟩ := h
  let U : Set B := e ⁻¹' C.U
  let V : Set B := e ⁻¹' C.V
  let eU : U ≃ₜ C.U := e.subtype (fun _ ↦ Iff.rfl)
  let eV : V ≃ₜ C.V := e.subtype (fun _ ↦ Iff.rfl)
  let eI : ↥(U ∩ V) ≃ₜ ↥(C.U ∩ C.V) := e.subtype (fun _ ↦ Iff.rfl)
  refine ⟨{
    U := U
    V := V
    open_U := C.open_U.preimage e.continuous
    open_V := C.open_V.preimage e.continuous
    cover := ?_
    mem_U := C.mem_U
    mem_V := C.mem_V
    left := eU.trans C.left
    right := eV.trans C.right
    contract := ?_ }⟩
  · change e ⁻¹' C.U ∪ e ⁻¹' C.V = univ
    rw [← preimage_union, C.cover, preimage_univ]
  · intro K _ _ f
    obtain ⟨y, hy⟩ := C.contract (eI.toContinuousMap.comp f)
    refine ⟨eI.symm y, ?_⟩
    have hh := (ContinuousMap.Homotopic.refl eI.symm.toContinuousMap).comp hy
    have hleft : eI.symm.toContinuousMap.comp (eI.toContinuousMap.comp f) = f := by
      apply ContinuousMap.ext
      intro z
      exact eI.symm_apply_apply (f z)
    have hright : eI.symm.toContinuousMap.comp (ContinuousMap.const K y) =
        ContinuousMap.const K (eI.symm y) := by
      ext z
      rfl
    simpa only [hleft, hright] using hh

end ComplexGeometry
