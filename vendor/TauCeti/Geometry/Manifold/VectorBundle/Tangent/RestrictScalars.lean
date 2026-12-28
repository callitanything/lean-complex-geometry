/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Tangent/RestrictScalars.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Restriction of scalars of tangent bundles

The tangent bundle of a complex manifold and that of its underlying real manifold have
canonically diffeomorphic total spaces over the real field. The identification fixes the base
and reads a tangent vector in the same preferred chart coordinates on both sides. It commutes
with tangent maps of differentiable maps. In particular, realification preserves not just
pointwise derivatives but the smooth structure of the whole tangent bundle.

`restrictScalarsDiffeomorph` upgrades `restrictScalarsHomeomorph` to any regularity `n` for the
smaller-field product model. Only `C¹` base structures are needed to form the topological tangent
bundles: the comparison is the identity in their bundle coordinates even when the total spaces
are not themselves `C^n` manifolds. For a smooth complex manifold, it identifies its realified
complex tangent bundle with the tangent bundle of the underlying real manifold.

We work with arbitrary compatible normed field extensions and self-modelled manifolds.
The fibrewise linear comparison uses the native self-model over the smaller field.
The comparison uses `ModelWithCorners.tangentCoordChange_restrictScalars` on chart overlaps;
no equality of the two tangent-bundle topologies is assumed. Both manifold instances are
explicit so that both tangent-bundle topologies can be named. The smaller-field instance can
always be installed locally using `IsManifold.restrictScalars`.

## Main results

* `TangentSpace.complexToRealEquiv`: the fibrewise real-linear comparison for `ℝ ⊆ ℂ`.
* `TangentBundle.restrictScalarsHomeomorph` and `TangentBundle.restrictScalarsDiffeomorph`:
  the topological and smooth total-space comparisons.
* `TangentBundle.restrictScalarsHomeomorph_tangentMap`: compatibility with tangent maps.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Chapter 1.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- The tangent space at `x` of a complex manifold is, over `ℝ`, the tangent space at `x` of the
underlying real manifold: a tangent vector is read in the same model coordinates on both sides.
This is the fibre of `TangentBundle.restrictScalarsHomeomorph` for `ℝ ⊆ ℂ`. It is stated only
for this pair of fields because Mathlib gives tangent spaces over `ℂ` their real structure through
`Module.complexToReal`; for a general field extension there is no `𝕜`-module structure on tangent
spaces over `𝕜'`. -/
def complexToRealEquiv (x : M) : TangentSpace 𝓘(ℂ, E) x ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  ((tangentSpaceCastModel 𝓘(ℂ, E) x).restrictScalars ℝ).trans
    (tangentSpaceCastModel 𝓘(ℝ, E) x).symm

@[simp]
theorem complexToRealEquiv_apply (x : M) (v : TangentSpace 𝓘(ℂ, E) x) :
    complexToRealEquiv x v =
      (tangentSpaceCastModel 𝓘(ℝ, E) x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x v) :=
  (rfl)

end TangentSpace

namespace TangentBundle

variable (𝕜 : Type*) {𝕜' : Type*}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
  [IsScalarTower 𝕜 𝕜' E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M]

/-- The identification of tangent-bundle carriers reads both tangent vectors in the same
preferred model coordinates. Continuity is established separately using bundle charts. -/
private def restrictScalarsEquiv : TangentBundle 𝓘(𝕜', E) M ≃ TangentBundle 𝓘(𝕜, E) M where
  toFun p := ⟨p.proj, (tangentSpaceCastModel 𝓘(𝕜, E) p.proj).symm
    (tangentSpaceCastModel 𝓘(𝕜', E) p.proj p.snd)⟩
  invFun p := ⟨p.proj, (tangentSpaceCastModel 𝓘(𝕜', E) p.proj).symm
    (tangentSpaceCastModel 𝓘(𝕜, E) p.proj p.snd)⟩
  left_inv p := by simp
  right_inv p := by simp

variable [IsManifold 𝓘(𝕜', E) 1 M] [IsManifold 𝓘(𝕜, E) 1 M]

private theorem trivializationAt_restrictScalarsEquiv (x : M)
    (p : TangentBundle 𝓘(𝕜', E) M) (hp : p.proj ∈ (chartAt E x).source) :
    trivializationAt E (TangentSpace 𝓘(𝕜, E)) x (restrictScalarsEquiv 𝕜 M p) =
      trivializationAt E (TangentSpace 𝓘(𝕜', E)) x p := by
  have h := TauCeti.tangentCoordChange_modelWithCornersSelf_restrictScalars_apply 𝕜 (𝕜' := 𝕜')
    ⟨mem_chart_source E p.proj, hp⟩ (tangentSpaceCastModel 𝓘(𝕜', E) p.proj p.snd)
  rw [TangentBundle.trivializationAt_apply, TangentBundle.trivializationAt_apply]
  -- The carrier equivalence is defined through the model casts; the coordinate changes
  -- below act on the resulting vectors in E.
  change (p.proj, tangentCoordChange 𝓘(𝕜, E) p.proj x p.proj
    (tangentSpaceCastModel 𝓘(𝕜', E) p.proj p.snd)) =
    (p.proj, tangentCoordChange 𝓘(𝕜', E) p.proj x p.proj
      (tangentSpaceCastModel 𝓘(𝕜', E) p.proj p.snd))
  rw [h]

private theorem continuous_restrictScalarsEquiv :
    Continuous (restrictScalarsEquiv 𝕜 (𝕜' := 𝕜') (E := E) M) := by
  apply continuous_iff_continuousAt.2
  intro p
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj E (TangentSpace 𝓘(𝕜', E))).continuousAt, ?_⟩
  have hchart := ((FiberBundle.continuousAt_totalSpace E
    (id : TangentBundle 𝓘(𝕜', E) M → _) (x₀ := p)).1 continuousAt_id).2
  apply hchart.congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj E (TangentSpace 𝓘(𝕜', E))).continuousAt
    ((chartAt E p.proj).open_source.mem_nhds (mem_chart_source E p.proj))] with q hq
  exact congrArg Prod.snd (trivializationAt_restrictScalarsEquiv 𝕜 (𝕜' := 𝕜') M p.proj q hq)

private theorem continuous_restrictScalarsEquiv_symm :
    Continuous (restrictScalarsEquiv 𝕜 (𝕜' := 𝕜') (E := E) M).symm := by
  apply continuous_iff_continuousAt.2
  intro p
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj E (TangentSpace 𝓘(𝕜, E))).continuousAt, ?_⟩
  have hchart := ((FiberBundle.continuousAt_totalSpace E
    (id : TangentBundle 𝓘(𝕜, E) M → _) (x₀ := p)).1 continuousAt_id).2
  apply hchart.congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj E (TangentSpace 𝓘(𝕜, E))).continuousAt
    ((chartAt E p.proj).open_source.mem_nhds (mem_chart_source E p.proj))] with q hq
  have h := congrArg Prod.snd
    (trivializationAt_restrictScalarsEquiv 𝕜 (𝕜' := 𝕜') M p.proj
      ((restrictScalarsEquiv 𝕜 (𝕜' := 𝕜') M).symm q) hq).symm
  rw [Equiv.apply_symm_apply] at h
  -- The inverse carrier equivalence fixes the base by its definition.
  convert h using 1 <;> rfl

/-- The tangent bundle over a normed field extension is canonically homeomorphic to the
tangent bundle of the manifold with scalars restricted. The base point and preferred tangent
coordinates are unchanged. For `ℝ ⊆ ℂ`, this identifies the complex tangent bundle with the
real tangent bundle as topological bundles. -/
def restrictScalarsHomeomorph : TangentBundle 𝓘(𝕜', E) M ≃ₜ TangentBundle 𝓘(𝕜, E) M where
  toEquiv := restrictScalarsEquiv 𝕜 M
  continuous_toFun := continuous_restrictScalarsEquiv 𝕜 M
  continuous_invFun := continuous_restrictScalarsEquiv_symm 𝕜 M

/-- Scalar restriction reads the tangent vector in the same model coordinates. -/
@[simp]
theorem restrictScalarsHomeomorph_apply (x : M) (v : TangentSpace 𝓘(𝕜', E) x) :
    restrictScalarsHomeomorph 𝕜 M ⟨x, v⟩ =
      ⟨x, (tangentSpaceCastModel 𝓘(𝕜, E) x).symm
        (tangentSpaceCastModel 𝓘(𝕜', E) x v)⟩ := (rfl)

variable {M} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedSpace 𝕜' E'] [IsScalarTower 𝕜 𝕜' E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N]
  [IsManifold 𝓘(𝕜', E') 1 N] [IsManifold 𝓘(𝕜, E') 1 N]

end TangentBundle
