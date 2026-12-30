/-
Adapted from AtiyahSinger/Topology/CompactSupportCharacterNaturality.lean
and AtiyahSinger/Geometry/TangentCharacteristicClasses.lean,
Lean-Atiyah-Singer, revision 687bb244144ef6153199ae953fc63610221267e4.
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
Modified for lean-complex-geometry. The source is the real tangent total space.
-/
module

public import AtiyahSinger.Geometry.TangentCharacteristicClasses
public import AtiyahSinger.Topology.CompactSupportCharacterNaturality
public import AtiyahSinger.Topology.CompactSupportCohomologyProperFunctoriality

@[expose] public section

/-! Transport the supported character from a complex total space to the
real tangent bundle by the same homeomorphism in K-theory and cohomology. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open scoped Manifold ContDiff

attribute [local instance] t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal
  t2Space_totalSpace locallyCompactSpace_totalSpace

variable {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ X]
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  {F : Y → Type} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]

local notation "W" => EuclideanSpace ℝ (Fin m)
local notation "RT" => (TangentSpace 𝓘(ℝ, W) : X → Type)
local notation "TM" => TangentBundle 𝓘(ℝ, W) X

theorem tangent_character_pullback
    (G : SmoothTangentMetric (n := m) (M := X)) (h : ContinuousHermitianMetric F)
    (r : ℕ) (hr : ∀ y, Module.finrank ℂ (F y) = r)
    (e : TM ≃ₜ TotalSpace Unit F) (u : CompactSupportKZero (TotalSpace Unit F)) (j : ℕ) :
    G.tangentCompactSupportChernCharacterComponent j (compactSupportKZeroHomeomorph e.symm u) =
      compactSupportCohomologyHomeomorphPullback ℚ e (2 * j)
        (h.compactSupportChernCharacterComponent r hr j u) := by
  let : RiemannianBundle RT := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle W RT :=
    ⟨⟨G.inner, G.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  apply (compactSupportCohomologyToOnePoint_bundle_bijective ℚ m RT (2 * j)).injective
  rw [G.tangentCompactSupportChernCharacterComponent_toOnePoint,
    ← compactSupportCohomologyProperPullback_homeomorph,
    compactSupportCohomologyProperPullback_toOnePoint,
    h.compactSupportChernCharacterComponent_toOnePoint]
  exact (reducedChernCharacterComponent_pullback
    (OnePoint.infty : OnePoint TM) (OnePoint.infty : OnePoint (TotalSpace Unit F))
      (properOnePointMap (⟨e, e.continuous⟩ : C(TM, TotalSpace Unit F)) e.isProperMap)
      rfl u j).symm

end IndexInterop
