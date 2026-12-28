/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/SectionAlongMap/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Coordinates of vector-bundle sections along maps

Reading a dependent section in a fixed bundle trivialization gives a model-fibre-valued map
on the parameter domain. This permits manifold differentiation, in particular for covariant
differentiation of tangent fields along maps in submanifold geometry.

The coordinate reading and its algebra laws require only a vector bundle over a topological
space. A section continuous into the total space has a continuous coordinate reading in any
trivialization containing the image point. For a differentiable base map, differentiability of
the total-space section at a point is equivalent to differentiability of its coordinate reading
in any trivialization containing the image point; for instance the tautological section of `V`
along the bundle projection has a differentiable coordinate reading
(`TauCeti.Manifold.mdifferentiableAt_sectionCoord_snd`). The corresponding equivalences within a set
hold both for differentiability and for higher manifold regularity. On a boundaryless source, a
`C^n` section read through an inverse chart is `C^n` in the ordinary sense
(`TauCeti.Manifold.contDiffAt_sectionCoord_comp_extChartAt_symm`), and a differentiable one is
differentiable
(`TauCeti.Manifold.differentiableAt_sectionCoord_comp_extChartAt_symm`). A differentiable coordinate
reading has differentiable coordinates in any basis of the model fibre
(`TauCeti.Manifold.mdifferentiableAt_repr_sectionCoord`). On the base set, a section
expands in the local frame of a model-fibre basis with coefficients read from its coordinate
reading (`TauCeti.Manifold.eq_sum_repr_sectionCoord_smul_localFrame`).
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

variable {N : Type*} (γ : N → M) (W : ∀ t, V (γ t))

variable (𝕜) in
/-- The model-fibre reading of sections along `γ`: `sectionCoord 𝕜 γ W x t` reads `W t` in the
vector-bundle trivialization centred at `x`. The reading is defined everywhere, carrying
Mathlib's junk value `0` at parameters with `γ t` outside `(trivializationAt F V x).baseSet`, and
is `𝕜`-linear in the section `W`. -/
def sectionCoord : (∀ t, V (γ t)) →ₗ[𝕜] M → N → F :=
  LinearMap.pi fun x ↦ LinearMap.piMap fun t ↦
    ((trivializationAt F V x).continuousLinearMapAt 𝕜 (γ t)).toLinearMap

/-- The defining formula for the coordinate reading of a section along a map. -/
@[simp]
theorem sectionCoord_apply (x : M) (t : N) :
    sectionCoord 𝕜 (F := F) (V := V) γ W x t =
      (trivializationAt F V x).continuousLinearMapAt 𝕜 (γ t) (W t) :=
  (rfl)

/-- Coordinate reading commutes with pointwise scalar multiplication of a section along a map. -/
@[simp]
theorem sectionCoord_fun_smul (f : N → 𝕜) (x : M) :
    sectionCoord 𝕜 (F := F) γ (fun t ↦ f t • W t) x = f • sectionCoord 𝕜 (F := F) γ W x := by
  ext t
  simp only [sectionCoord_apply, Pi.smul_apply', map_smul]

/-- The zero section along a map, written as a function, has zero coordinate reading. -/
@[simp]
theorem sectionCoord_fun_zero (x : M) :
    sectionCoord 𝕜 (F := F) γ (fun t ↦ (0 : V (γ t))) x = 0 := by
  rw [← Pi.zero_def, map_zero, Pi.zero_apply]

/-- The coordinate reading of a reparametrized section is the composition of its reading with the
reparametrizing function. -/
@[simp]
theorem sectionCoord_comp {P : Type*} (φ : P → N) (x : M) :
    sectionCoord 𝕜 (F := F) (γ ∘ φ) (fun t ↦ W (φ t)) x =
      sectionCoord 𝕜 (F := F) γ W x ∘ φ := by
  ext t
  simp only [sectionCoord_apply, Function.comp_apply]

/-! ### Local-frame expansion -/

section Continuity

variable [TopologicalSpace N]

end Continuity

variable
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [ContMDiffVectorBundle 1 F V I]

end TauCeti.Manifold
