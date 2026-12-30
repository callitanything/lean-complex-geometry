/-
The reduction to a fixed-rank metric presentation is adapted from
AtiyahSinger/Topology/ChernCharacterNormalization.lean,
Lean-Atiyah-Singer, revision 687bb244144ef6153199ae953fc63610221267e4.
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import ComplexGeometryHRR.SurfaceTodd
public import AtiyahSinger.Topology.GlobalChernLocalComparison

@[expose] public section

/-! The first component of the global Chern character in constant rank. -/
noncomputable section
open Bundle CategoryTheory AtiyahSinger AtiyahSinger.ComplexBundle
namespace IndexInterop

variable {X : Type} [TopologicalSpace X]
  (F : X → Type) [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (h : ContinuousHermitianMetric F)

theorem global_character_first (r : ℕ) (hr : ∀ x, Module.finrank ℂ (F x) = r) :
    globalChernCharacterComponent F h 1 = rationalChern F h 1 := by
  have ha := globalChernCharacterComponent_pullback_eq_chernCharacterComponent
    F h (ContinuousMap.id X) F h r hr (pullbackIdIso (E := F)).symm 1
  have hb := globalChernClass_pullback_eq_chernClass
    F h (ContinuousMap.id X) F h r hr (pullbackIdIso (E := F)).symm 1
  have hid (R : Type) [CommRing R] : singularCohomologyPullback R (ContinuousMap.id X) (2 * 1) =
      𝟙 (singularCohomology R X (2 * 1)) := (singularCohomologyFunctor R (2 * 1)).map_id _
  rw [hid, ModuleCat.id_apply] at ha hb
  let : ∀ x, NormedAddCommGroup (F x) := h.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (F x) := h.fiberInnerProductSpace
  let := nativeModelTopology F (EuclideanSpace ℂ (Fin r))
  let := h.nativeFiberBundle r hr
  let := h.nativeVectorBundle r hr
  exact ha.trans ((chernCharacterComponent_one r F (h.nativeModelMetric r)).trans
    (congrArg (singularCohomologyRationalization X 2) hb.symm))

end IndexInterop
