/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Trivial.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth maps into trivial bundles

The trivial bundle `Bundle.Trivial B F` has the single global trivialization
`Bundle.Trivial.trivialization B F`, so a map into its total space is smooth (or differentiable at
a point) exactly when its base map and its fibre map into `F` are; in particular its constant
sections are smooth, the underlying `F`-valued function of a smooth section is smooth
(`ContMDiffSection.contMDiff_coe_trivial`), a fixed continuous linear map applied fibrewise is
smooth on the total space (`Bundle.Trivial.contMDiff_totalSpace_map`), and a section is
differentiable at a point exactly when its fibre map is
(`Bundle.Trivial.mdifferentiableAt_section_iff`). `Bundle.Trivial.homeomorphProd` upgrades to a
`C^n` diffeomorphism `Bundle.Trivial.diffeomorphProd` between
`TotalSpace F (Bundle.Trivial B F)` and `B × F`. When the fibre `W` is instead a finite-dimensional
Hausdorff topological module over a complete nontrivially normed field `𝕜` without a fixed norm,
`TauCeti.TrivialModel 𝕜 W` supplies `Fin (Module.finrank 𝕜 W) → 𝕜` as a nominal coordinate model
fibre equipping `Bundle.Trivial B W` with a `C^n` vector bundle structure without `AddCommGroup`
diamonds on `W`.

The topology, fibre bundle, vector bundle, and `C^n` vector bundle instances for
`TauCeti.TrivialModel` directly adapt Mathlib's `Bundle.Trivial.fiberBundle`
(`Mathlib.Topology.FiberBundle.Constructions`), `Bundle.Trivial.vectorBundle`
(`Mathlib.Topology.VectorBundle.Constructions`), and `Bundle.Trivial.contMDiffVectorBundle`
(`Mathlib.Geometry.Manifold.VectorBundle.Basic`) by Nicolò Cavalleri, Sébastien Gouëzel,
Heather Macbeth, and Floris van Doorn.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}

namespace Bundle.Trivial

/-- A map into the trivial bundle is smooth at a point exactly when its base map and its fibre
map are smooth there. -/
theorem contMDiffAt_mk_iff {b : M → B} {f : M → F} {x : M} :
    ContMDiffAt J (I.prod 𝓘(𝕜, F)) n
        (fun y ↦ TotalSpace.mk' F (E := Trivial B F) (b y) (f y)) x ↔
      ContMDiffAt J I n b x ∧ ContMDiffAt J 𝓘(𝕜, F) n f x := by
  rw [Bundle.contMDiffAt_totalSpace_iff]
  simp

/-- A map into the trivial bundle is smooth exactly when its base map and its fibre map are
smooth. -/
theorem contMDiff_mk_iff {b : M → B} {f : M → F} :
    ContMDiff J (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F (E := Trivial B F) (b y) (f y)) ↔
      ContMDiff J I n b ∧ ContMDiff J 𝓘(𝕜, F) n f :=
  (forall_congr' fun _ ↦ contMDiffAt_mk_iff).trans forall_and

section Diffeomorph

variable (I B F n)

end Diffeomorph

end Bundle.Trivial
end

/-! ### Trivial bundles with finite-dimensional topological-module fibres -/

noncomputable section
namespace TauCeti

namespace TrivialModel
section Normed
variable {𝕜 W : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup W] [Module 𝕜 W]

end Normed

section FiberBundle
variable {𝕜 B W : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [TopologicalSpace B]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul 𝕜 W] [T2Space W] [FiniteDimensional 𝕜 W]

variable {EB HB EM HM M : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {I : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B] [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  [TopologicalSpace HM] {J : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {n : ℕ∞ω} {b : M → B} {f : M → W}

end FiberBundle
end TrivialModel
end TauCeti
end
