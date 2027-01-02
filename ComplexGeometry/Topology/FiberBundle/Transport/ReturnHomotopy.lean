module

import ComplexGeometry.Topology.FiberBundle.Transport.ContinuousMarking
public import ComplexGeometry.Topology.Lattice.TranslationPeriods
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import ComplexGeometry.Topology.FiberBundle.Transport.ChangeMarking

/-!
# Homotopies comparing fiber coordinates after a period
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

open RationalCohomology

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace F]
  {p : X → B} {u : ℂ → B} (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  [T2Space X] [CompactSpace F]
  (he : Continuous fun z : ℂ × F ↦ (e z.1 z.2).val)

/-- Change from the marking at a period to the one at zero. -/
def markingReturn (w : translationPeriods u) : F ≃ₜ F :=
  changeMarking (e w.val) (e 0) (mem_translationPeriods.mp w.property).eq

include he in
theorem markingReturn_homotopic (v : ℂ) (w : translationPeriods u) :
    (changeMarking (e (v + w.val)) (e v) (w.property v)).toContinuousMap.Homotopic
      (markingReturn e w).toContinuousMap := by
  let T (z : ℂ × F) := changeMarking (e (z.1 + w.val)) (e z.1)
      (w.property z.1) z.2
  have ht : Continuous T := continuous_changeMarking (u := fun z ↦ u (z + w.val))
    (fun z ↦ e (z + w.val)) e w.property
    (he.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)) he
  let γ := PathConnectedSpace.somePath v 0
  let H : C(unitInterval × F,F) := ⟨fun z ↦ T (γ z.1,z.2),
    ht.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨⟨H, ?_, ?_⟩⟩
  · intro x
    change T (γ 0,x) = _
    rw [γ.source]
    rfl
  · intro x
    change T (γ 1,x) = _
    rw [γ.target]
    apply (changeMarking_eq _ _ _ _ _).mpr
    change (e (0 + w.val) x).val = (e 0 (markingReturn e w x)).val
    rw [zero_add]
    exact (changeMarking_apply _ _ _ _).symm

end ComplexGeometry
