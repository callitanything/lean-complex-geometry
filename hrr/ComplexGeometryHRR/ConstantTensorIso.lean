/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/- Adapted from `AtiyahSinger/Topology/TrivialSupportProduct.lean`,
`constantExternalTensorHom`, Lean-Atiyah-Singer 687bb244144ef6153199ae953fc63610221267e4,
Apache 2.0. Here both factors live over the same base, and the result is an isomorphism. -/
module

public import ComplexGeometryHRR.FiniteTensorContinuity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import AtiyahSinger.Topology.BundleTensor
public import AtiyahSinger.Topology.ModelBundleTopology

@[expose] public section

noncomputable section
namespace IndexInterop
open AtiyahSinger.ComplexBundle Bundle
open scoped TensorProduct
attribute [local instance] tensorTopology isFiniteRank_tensor isFiniteRank_pullback

variable {Y E F H : Type} [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]

def constantTensorHom (L : E ⊗[ℂ] F →ₗ[ℂ] H) :
    letI := modelTopology E (Bundle.Trivial Y E)
    letI := modelTopology F (Bundle.Trivial Y F)
    letI := modelTopology H (Bundle.Trivial Y H)
    Hom (fun y : Y ↦ (Bundle.Trivial Y E) y ⊗[ℂ] (Bundle.Trivial Y F) y)
      (Bundle.Trivial Y H) := by
  let := modelTopology E (Bundle.Trivial Y E)
  let := modelTopology F (Bundle.Trivial Y F)
  let := modelTopology H (Bundle.Trivial Y H)
  let eE := (unitTotalHomeomorph E (Bundle.Trivial Y E)).trans (Bundle.Trivial.homeomorphProd Y E)
  let eF := (unitTotalHomeomorph F (Bundle.Trivial Y F)).trans (Bundle.Trivial.homeomorphProd Y F)
  let eH := (unitTotalHomeomorph H (Bundle.Trivial Y H)).trans (Bundle.Trivial.homeomorphProd Y H)
  refine ⟨fun _ ↦ L, ?_⟩
  apply continuous_iSup_dom.mpr
  intro m
  apply continuous_coinduced_dom.mpr
  let D := TotalSpace Unit (fun y : Y ↦ (Fin m → E) × (Fin m → F))
  let : TopologicalSpace D := TopologicalSpace.induced
    (fun z : D ↦ (z.proj,
      (fun i ↦ (⟨z.proj, z.snd.1 i⟩ : TotalSpace Unit (Bundle.Trivial Y E))),
      (fun i ↦ (⟨z.proj, z.snd.2 i⟩ : TotalSpace Unit (Bundle.Trivial Y F))))) inferInstance
  have hc : Continuous (fun z : D ↦ (z.proj,
      (fun i ↦ (⟨z.proj, z.snd.1 i⟩ : TotalSpace Unit (Bundle.Trivial Y E))),
      (fun i ↦ (⟨z.proj, z.snd.2 i⟩ : TotalSpace Unit (Bundle.Trivial Y F))))) := continuous_induced_dom
  have hs : Continuous (fun z : D ↦ ∑ i : Fin m, L (z.snd.1 i ⊗ₜ[ℂ] z.snd.2 i)) := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_linear_tmul L).comp
      (((eE.continuous.snd).comp ((continuous_apply i).comp hc.snd.fst)).prodMk
        ((eF.continuous.snd).comp ((continuous_apply i).comp hc.snd.snd)))
  apply (eH.symm.continuous.comp (hc.fst.prodMk hs)).congr
  intro z
  change (⟨z.proj, ∑ i : Fin m, L (z.snd.1 i ⊗ₜ[ℂ] z.snd.2 i)⟩ :
      TotalSpace Unit (Bundle.Trivial Y H)) = ⟨z.proj, L (∑ i, z.snd.1 i ⊗ₜ[ℂ] z.snd.2 i)⟩
  rw [map_sum]

def constantTensorIso (L : E ⊗[ℂ] F ≃ₗ[ℂ] H) :
    letI := modelTopology E (Bundle.Trivial Y E)
    letI := modelTopology F (Bundle.Trivial Y F)
    letI := modelTopology H (Bundle.Trivial Y H)
    Iso (fun y : Y ↦ (Bundle.Trivial Y E) y ⊗[ℂ] (Bundle.Trivial Y F) y)
      (Bundle.Trivial Y H) := by
  letI := modelTopology E (Bundle.Trivial Y E)
  letI := modelTopology F (Bundle.Trivial Y F)
  letI := modelTopology H (Bundle.Trivial Y H)
  letI := isFiniteRank_model E (Bundle.Trivial Y E)
  letI := isFiniteRank_model F (Bundle.Trivial Y F)
  letI := isFiniteRank_model H (Bundle.Trivial Y H)
  exact (constantTensorHom (Y := Y) L.toLinearMap).toIso (fun _ ↦ L.bijective)
