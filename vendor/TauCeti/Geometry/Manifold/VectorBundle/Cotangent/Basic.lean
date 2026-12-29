/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Cotangent/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Topology.FiberBundle.Countable
public import TauCeti.Topology.FiberBundle.LocallyCompact
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# The cotangent bundle of a manifold

The cotangent bundle `T*M` of a manifold `M` modelled on `I : ModelWithCorners 𝕜 E H` is the
total space of the bundle of continuous linear functionals on the tangent spaces,

`TauCeti.CotangentBundle I M = Bundle.TotalSpace (E →L[𝕜] 𝕜) (fun x ↦ TangentSpace I x →L[𝕜] 𝕜)`.

No new structure is chosen: its topology, fibre-bundle and vector-bundle structure, charts and
manifold structure, modelled on `I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)`, are those of Mathlib's bundle of
continuous linear maps from the tangent bundle to the trivial line bundle. In particular, the
projection is a submersion by `Bundle.isSubmersion_proj`, the zero section is smooth by
`Bundle.contMDiff_zeroSection`, and the fibrewise addition and scalar multiplication are the vector
space structures of the fibres.

This file computes the trivializations and charts in coordinates. The canonical trivialization at
`x` reads a covector `p` at `y` as `p ∘ (dφ_y)⁻¹`, where `φ` is the extended chart at `x` (the
tangent case of `TauCeti.dual_trivializationAt_apply_snd`), and it is the identity over `x` itself
(`TauCeti.CotangentBundle.inCoordinates_self`,
`TauCeti.CotangentBundle.continuousLinearMapAt_trivializationAt_self`,
`TauCeti.CotangentBundle.symmL_trivializationAt_self`). The preferred chart at a covector over
`x₀` sends a covector `p` at `x` to `(φ₀ x, p ∘ d(φ₀⁻¹))`, where `φ₀` is the extended chart of `M`
at `x₀` (`TauCeti.CotangentBundle.extChartAt_apply`,
`TauCeti.CotangentBundle.extChartAt_symm_apply`).
Consequently, a change of base chart `φ = φ₁ ∘ φ₀⁻¹` acts on cotangent coordinates by

`(q, p) ↦ (φ q, p ∘ (dφ_q)⁻¹)`,

the derivative of the inverse change of charts at `φ q`
(`TauCeti.CotangentBundle.extChartAt_extChartAt_symm`). The new covector pairs with the
pushed-forward tangent vector as the old covector pairs with the original one
(`TauCeti.CotangentBundle.extChartAt_extChartAt_symm_snd_apply_fderivWithin`).
This is the transformation law of covector components, dual to that of tangent vectors.
A map into the single fibre over a fixed point `q` moves only the fibre coordinate in these
charts, so its derivative is that of its covector part (`TauCeti.CotangentBundle.hasMFDerivAt_mk`),
and it is stationary exactly when its covector part is
(`TauCeti.CotangentBundle.mfderiv_mk_apply_eq_zero_iff`). The inclusion of that fibre is smooth
(`TauCeti.CotangentBundle.contMDiff_mk`).

Covectors pull back along the differential of a map `f : M → N`: a covector `p` at `f x` gives the
covector `p ∘ df_x` at `x`. For a family of covectors over a parameter manifold this is smooth:
`TauCeti.CotangentBundle.contMDiffAt_mk_comp_mfderiv` loses one degree of smoothness of `f`, as
the differential does. It gives the smoothness of the cotangent lift of a diffeomorphism
(`Diffeomorph.cotangent`). The map may also vary smoothly with the parameter
(`TauCeti.CotangentBundle.contMDiffAt_mk_comp_mfderiv_uncurry`), as the slice inclusions of a
product manifold do. Over an arbitrary topological parameter space, pulling back a continuous
family of covectors along a `C¹` map gives a continuous family
(`TauCeti.CotangentBundle.continuousAt_mk_comp_mfderiv`), and pairing a continuous family of
covectors at `f x` with the images under `df_x` of a continuous family of tangent vectors at `x` is
continuous when `f` is `C¹` (`TauCeti.CotangentBundle.continuousAt_snd_apply_mfderiv`).

Pairing a covector field along a map `u` with the image of a tangent field under a section `B` of
`End(TM)` is continuous wherever both fields are continuous into their bundles
(`ContMDiffSection.continuousAt_apply_apply`).

In a chart `c` into a normed space, differentiable with its inverse, a covector `ξ` at `x` is read
as the covector `ξ ∘ D(c⁻¹)(c x)` of the model space, and this reading is a bijection
(`OpenPartialHomeomorph.MDifferentiable.comp_mfderiv_symm_bijective`); in particular only the zero
covector is read as zero (`OpenPartialHomeomorph.MDifferentiable.comp_mfderiv_symm_eq_zero_iff`),
and only the zero covector of the model space pulls back along `c` to zero
(`OpenPartialHomeomorph.MDifferentiable.comp_mfderiv_eq_zero_iff`).
If charts `c` of `M` and `φ` of `N` read a map `ι : N → M` as a continuous linear map `L`, then by
the chain rule a covector at `ι y` vanishes on the image of `dι_y` exactly when its reading in `c`
vanishes on the range of `L` (`TauCeti.comp_mfderiv_eq_zero_iff_of_eq_linearMap`).

The construction follows the Zulip discussion `Cotangent Bundle as a Manifold` in the channel
`Is there code for X?`, which observed that Mathlib's continuous-linear-map bundle operations
already supply the cotangent total space with its manifold structure.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11.
-/

public section

open Bundle Set
open scoped Manifold Topology

namespace TauCeti

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H]

namespace CotangentBundle

variable {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I 1 M]

section Pullback

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N]
  {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] [TopologicalSpace HX]
  {IX : ModelWithCorners 𝕜 EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  {m n : WithTop ℕ∞}

end Pullback

section SigmaCompact

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

end SigmaCompact

end CotangentBundle

end TauCeti

namespace ContMDiffSection

open TauCeti

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {n : WithTop ℕ∞} {S : Type*} [TopologicalSpace S]
  {u : S → M} {w : (z : S) → TangentSpace I (u z)} {η : (z : S) → TangentSpace I (u z) →L[𝕜] 𝕜}

end ContMDiffSection

namespace OpenPartialHomeomorph.MDifferentiable

variable {𝕜 E H G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {c : OpenPartialHomeomorph M G}

/-- **Covectors read in a chart.** For an open partial homeomorphism `c` into a normed space,
differentiable with its inverse, and `x` in its source, reading a covector `ξ` at `x` in `c` as
`ξ ∘ D(c⁻¹)(c x)` is a bijection onto the covectors of `G`. -/
theorem comp_mfderiv_symm_bijective (hc : c.MDifferentiable I 𝓘(𝕜, G)) {x : M}
    (hx : x ∈ c.source) :
    Function.Bijective fun ξ : TangentSpace I x →L[𝕜] 𝕜 ↦ ξ ∘L mfderiv 𝓘(𝕜, G) I c.symm (c x) := by
  refine ⟨fun ξ₁ ξ₂ h ↦ ContinuousLinearMap.ext fun w ↦ ?_, fun η ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hc.symm.mfderiv_surjective (c.map_source hx) w
    exact congr($h u)
  · refine ⟨η ∘L mfderiv I 𝓘(𝕜, G) c (c.symm (c x)), ContinuousLinearMap.ext fun u ↦ ?_⟩
    exact congr_arg η congr($(hc.comp_symm_deriv (c.map_source hx)) u)

/-- For an open partial homeomorphism `c` into a normed space, differentiable with its inverse, and
`y` in its target, a covector `η` of `G` pulls back along `c` at `c⁻¹ y` to the zero covector
`η ∘ Dc(c⁻¹ y)` exactly when it is zero, since `Dc(c⁻¹ y)` has the right inverse `D(c⁻¹)(y)`. -/
theorem comp_mfderiv_eq_zero_iff (hc : c.MDifferentiable I 𝓘(𝕜, G)) {y : G}
    (hy : y ∈ c.target) {η : G →L[𝕜] 𝕜} :
    η ∘L mfderiv I 𝓘(𝕜, G) c (c.symm y) = 0 ↔ η = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun u ↦ ?_,
    fun h ↦ h ▸ ContinuousLinearMap.zero_comp _⟩
  have hu : mfderiv I 𝓘(𝕜, G) c (c.symm y) (mfderiv 𝓘(𝕜, G) I c.symm y u) = u :=
    congr($(hc.comp_symm_deriv hy) u)
  rw [zero_apply, ← hu]
  exact congr($h (mfderiv 𝓘(𝕜, G) I c.symm y u))

end OpenPartialHomeomorph.MDifferentiable

namespace TauCeti

variable {𝕜 E H G E' H' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

end TauCeti
