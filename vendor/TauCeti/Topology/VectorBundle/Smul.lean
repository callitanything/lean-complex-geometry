/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/Smul.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.VectorBundle.Basic

/-!
# Fibrewise scalar multiplication on a topological vector bundle

Scalar multiplication in the fibres of a topological vector bundle `E → B` is jointly continuous as
a map `𝕜 × TotalSpace F E → TotalSpace F E`: in a linear trivialization it becomes scalar
multiplication in the model fibre `F`. Consequently a continuous map into the total space,
rescaled fibrewise by a continuous scalar function, is again continuous. This is the topological
counterpart of `ContMDiff.smul_totalSpace`, needing no charts on the base, and it supplies, for
instance, the straight-line homotopy `t • s` from the zero section to a section `s` over an
arbitrary topological space. Scaling every vector by `t ∈ [0, 1]` contracts the total space of a
real vector bundle onto its zero section, so the projection is a homotopy equivalence with homotopy
inverse the zero section (`TauCeti.VectorBundle.totalSpaceHomotopyEquiv`).

Conversely, the scalar function is recovered continuously from the two maps: if one map into the
total space is a scalar multiple of another, nonzero at a point, and both are continuous there,
then so is the scalar (`TauCeti.VectorBundle.continuousAt_of_eventually_eq_smul`). This is how a
reparametrization factor between two vector fields along a curve is shown to be continuous.
-/

public section

open Bundle Topology Filter

variable {𝕜 B F X : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] [TopologicalSpace X]

namespace TauCeti.VectorBundle

variable (𝕜 F E) in
/-- Fibrewise scalar multiplication on the total space of a topological vector bundle is jointly
continuous. -/
theorem continuous_smul :
    Continuous fun p : 𝕜 × TotalSpace F E ↦ TotalSpace.mk' F p.2.proj (p.1 • p.2.snd) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨((FiberBundle.continuous_proj F E).comp continuous_snd).continuousAt, ?_⟩
  set e := trivializationAt F E p₀.2.proj
  have hsrc : e.source ∈ 𝓝 p₀.2 :=
    e.open_source.mem_nhds (FiberBundle.mem_trivializationAt_proj_source)
  -- Near `p₀` the point lies over the base set of `e`, where `e` is linear on the fibre.
  have hcoord : ContinuousAt (fun p : 𝕜 × TotalSpace F E ↦ p.1 • (e p.2).2) p₀ :=
    continuousAt_fst.smul
      ((continuous_snd.continuousAt.comp (e.continuousOn.continuousAt hsrc)).comp continuousAt_snd)
  refine hcoord.congr ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds hsrc] with p hp
  have hb : p.2.proj ∈ e.baseSet := e.mem_source.1 hp
  simp only [TotalSpace.mk', e.apply_eq_prod_continuousLinearEquivAt 𝕜 _ hb, map_smul]

end TauCeti.VectorBundle

/-- A continuous map into the total space of a vector bundle, rescaled fibrewise by a continuous
scalar function, is continuous. -/
theorem Continuous.smul_totalSpace {c : X → 𝕜} {φ : X → TotalSpace F E} (hc : Continuous c)
    (hφ : Continuous φ) : Continuous fun x ↦ TotalSpace.mk' F (φ x).proj (c x • (φ x).snd) :=
  (TauCeti.VectorBundle.continuous_smul 𝕜 F E).comp (hc.prodMk hφ)

namespace TauCeti.VectorBundle

open scoped ContinuousMap

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

variable (F) in
/-- **The total space of a real vector bundle is homotopy equivalent to the base**: the projection
`E → B` is a homotopy equivalence, with homotopy inverse the zero section. The homotopy from the
projection followed by the zero section to the identity of `E` is the fibrewise scaling
`(t, v) ↦ t • v`. -/
def totalSpaceHomotopyEquiv : TotalSpace F E ≃ₕ B where
  toFun := ⟨π F E, FiberBundle.continuous_proj F E⟩
  invFun := ⟨zeroSection F E, Trivialization.continuous_zeroSection ℝ⟩
  left_inv := ⟨{
    toFun := fun p ↦ TotalSpace.mk' F p.2.proj ((p.1 : ℝ) • p.2.snd)
    continuous_toFun :=
      (continuous_subtypeVal.comp continuous_fst).smul_totalSpace continuous_snd
    map_zero_left := fun v ↦ congrArg (TotalSpace.mk' F v.proj) (zero_smul ℝ v.snd)
    map_one_left := fun v ↦ congrArg (TotalSpace.mk' F v.proj) (one_smul ℝ v.snd) }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

variable (F) in
@[simp]
theorem coe_totalSpaceHomotopyEquiv : ⇑(totalSpaceHomotopyEquiv F E) = π F E :=
  (rfl)

variable (F) in
@[simp]
theorem coe_totalSpaceHomotopyEquiv_symm :
    ⇑(totalSpaceHomotopyEquiv F E).symm = zeroSection F E :=
  (rfl)

end TauCeti.VectorBundle
