/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/SphereBundle/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import TauCeti.Topology.VectorBundle.EulerClass
import Mathlib.Analysis.Normed.Module.Ball.Action
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.VectorBundle.Smul
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic
public import TauCeti.Topology.FiberBundle.Trivialization
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Disc and sphere bundles and the Thom pair

Let `E → B` be a real vector bundle. A **fibre gauge** on `E` is a continuous function `ρ` on the
total space which is positively homogeneous on each fibre, `ρ (t • v) = t * ρ v` for `t ≥ 0`, and
positive off the zero section (`TauCeti.IsFiberGauge`). Its disc bundle `D_ρ(E)` and sphere bundle
`S_ρ(E)` are the vectors with `ρ v ≤ 1` and `ρ v = 1` (`TauCeti.gaugeDiscBundle`,
`TauCeti.gaugeSphereBundle`). The main example is the fibre norm when it is continuous on the total
space (`TauCeti.isFiberGauge_norm`), for instance for a continuous Riemannian vector bundle
(`TauCeti.continuous_norm_bundle`); its disc and sphere bundles are the unit disc bundle `D(E)` and
the unit sphere bundle `S(E)` (`TauCeti.discBundle`, `TauCeti.sphereBundle`). Another is the
square root of a continuous function `q` which is positively homogeneous of degree two on the
fibres and positive off the zero section (`TauCeti.isFiberGauge_sqrt`), such as `v ↦ Q_b(v, v)` for
a continuous family of positive definite quadratic forms `Q_b`. Its disc bundle `{q ≤ 1}` need not
be the unit disc bundle of any norm already carried by the fibres: for instance the negative disc
bundle `{-½ Hess(v, v) ≤ ε}` of a Morse–Bott critical submanifold, where `q v = -Hess(v, v) / (2ε)`
on the negative normal bundle. Dividing a fibre gauge by a continuous positive radius function
`r : B → ℝ` on the base yields another fibre gauge (`TauCeti.IsFiberGauge.div_comp_proj`), whose
disc and sphere bundles are `{v | ρ v ≤ r v.proj}` and `{v | ρ v = r v.proj}`
(`TauCeti.gaugeDiscBundle_div`, `TauCeti.gaugeSphereBundle_div`). Each point of `S(E)` gives a
unit vector in its fibre (`TauCeti.unitSphereOfSphereBundle`), and the unit sphere bundle projects
continuously onto the base (`TauCeti.sphereBundleProj`), onto every point when the model fibre is
nonzero (`TauCeti.sphereBundleProj_surjective`). Fibrewise negation `v ↦ -v` is a fixed-point-free
involution of it over the base (`TauCeti.sphereBundleNeg`); for a line bundle it exchanges the two
unit vectors of each fibre (`TauCeti.eq_or_eq_sphereBundleNeg_of_sphereBundleProj_eq`). The disc
bundle of a fibre gauge contains the zero section
(`TauCeti.IsFiberGauge.zeroSection_mem_gaugeDiscBundle`). The pair `(D(E), S(E))`
(`TauCeti.discSpherePair`) is the gauge disc-sphere pair of the fibre norm
(`TauCeti.discSpherePair_eq_gaugeDiscSpherePair`). In rank zero every vector is zero, so the unit
sphere bundle is empty and the unit disc bundle is the whole total space
(`TauCeti.isEmpty_sphereBundle_of_subsingleton`, `TauCeti.discBundle_eq_univ_of_subsingleton`).
The disc bundle of a fibre gauge contains the zero section
(`TauCeti.IsFiberGauge.zeroSection_mem_gaugeDiscBundle`), so it projects onto the base, and the
base is compact when the disc bundle is
(`TauCeti.IsFiberGauge.compactSpace_of_compactSpace_gaugeDiscBundle`).

The unit disc and sphere bundles are closed in the total space (`TauCeti.isClosed_discBundle`,
`TauCeti.isClosed_sphereBundle`). For a finite-rank bundle whose fibres carry inner products, the
projection of the disc bundle onto the base is proper (`TauCeti.isProperMap_discBundle_proj`):
every vector of norm at most one is an orthonormal frame applied to a vector of the unit ball, and
the orthonormal frame bundle is proper over the base. So the projection to the base of a closed
part of the disc bundle is closed (`TauCeti.isClosed_image_proj_of_subset_discBundle`). For any
finite-rank bundle over a locally compact field, with fibres normed spaces and no inner product
needed, the unit disc of each fibre is compact
(`TauCeti.isCompact_discBundle_inter_proj_preimage_singleton`).

Radial rescaling compares a gauge disc-sphere pair with the Thom pair `(E, E₀)` of the bundle,
where `E₀` is the complement of the zero section:

* the inclusion `D_ρ(E) → E` is a homotopy equivalence, with homotopy inverse the radial
  retraction `v ↦ v / max 1 (ρ v)` (`TauCeti.gaugeDiscBundleHomotopyEquiv`);
* the inclusion `S_ρ(E) → E₀` is a homotopy equivalence, with homotopy inverse the normalization
  `v ↦ v / ρ v` (`TauCeti.gaugeSphereBundleHomotopyEquiv`). For the unit sphere bundle the
  inclusion `S(E) → E₀` (`TauCeti.sphereBundleInclusion`) is a morphism of topological spaces.
  When the fibres are normed and the fibre norm is continuous on the total space, so is the
  normalization `v ↦ v / ‖v‖` (`TauCeti.sphereBundleNormalization`), and the inclusion induces
  isomorphisms on cohomology (`TauCeti.isIso_singularCohomologyMap_sphereBundleInclusion`).

In both cases the homotopy is the straight line from the identity to the retraction, which only
rescales each vector by a positive factor. In general they do not combine into a homotopy
equivalence of pairs: when some fibre is nonzero, a continuous retraction of `E` onto `D_ρ(E)`
cannot carry all of `E₀` into `S_ρ(E)`. Comparing the long exact sequences of the two pairs
instead, the inclusion of pairs `(D_ρ(E), S_ρ(E)) ⟶ (E, E₀)` (`TauCeti.gaugeDiscSpherePairMap`)
induces isomorphisms on relative singular homology and cohomology with arbitrary coefficients in
every degree (`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap` and
`TauCeti.isIso_singularCohomologyMap_gaugeDiscSpherePairMap`), and on relative homology with local
coefficients (`TauCeti.isIso_twistedHomologyMap_gaugeDiscSpherePairMap`).

So Thom classes may be read on any gauge disc-sphere pair, and the cohomology of the deleted total
space `E₀` in the long exact sequence of the Thom pair is that of the sphere bundle, as in the
Gysin sequence. For these fibre-gauge comparisons no orientation, finite-dimensionality, norm on
the fibres or condition on the base is needed. The rank zero case is included: there `S_ρ(E)` (and
in particular `S(E)`, via `TauCeti.isEmpty_sphereBundle_of_subsingleton`) and `E₀` are empty and
`D_ρ(E) = E`.

The disc bundle of a fibre gauge also contracts radially onto the zero section, so its projection
to the base is a homotopy equivalence with homotopy inverse the zero section
(`TauCeti.gaugeDiscBundleProjHomotopyEquiv`).

For the unit sphere bundle of a bundle with normed fibres whose fibre norm is continuous on the
total space, with the connecting morphism `Hˡ(S(E)) ⟶ Hˡ⁺¹(E, E₀)` (`TauCeti.sphereBundleδ`), the
sequence

`⋯ ⟶ Hᵐ(E, E₀) ⟶ Hᵐ(B) ⟶ Hᵐ(S(E)) ⟶ Hᵐ⁺¹(E, E₀) ⟶ Hᵐ⁺¹(B) ⟶ ⋯`

of the Euler class maps, the pullback along `S(E) → B` and `TauCeti.sphereBundleδ` is exact
(`TauCeti.exact_eulerClass_singularCohomologyMap_sphereBundleProj`,
`TauCeti.exact_singularCohomologyMap_sphereBundleProj_sphereBundleδ`,
`TauCeti.exact_sphereBundleδ_eulerClass`).

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the pair `(E, E₀)`) and §12 (the Gysin sequence of the sphere bundle).
* A. Hatcher, *Vector Bundles and K-Theory*, §4.D (the disc and sphere bundles and the Thom
  space `D(E)/S(E)`).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Metric Set
open scoped unitInterval ContinuousMap

universe w v u uE

namespace TauCeti

section Sets

variable {B : Type w} {F : Type*} {E : B → Type uE}

/-- The disc bundle `D_ρ(E) = {ρ ≤ 1}` of a function `ρ` on the total space of a bundle, typically
a fibre gauge (`TauCeti.IsFiberGauge`). -/
def gaugeDiscBundle (ρ : TotalSpace F E → ℝ) : Set (TotalSpace F E) :=
  {v | ρ v ≤ 1}

/-- The sphere bundle `S_ρ(E) = {ρ = 1}` of a function `ρ` on the total space of a bundle,
typically a fibre gauge (`TauCeti.IsFiberGauge`). -/
def gaugeSphereBundle (ρ : TotalSpace F E → ℝ) : Set (TotalSpace F E) :=
  {v | ρ v = 1}

@[simp]
theorem mem_gaugeSphereBundle {ρ : TotalSpace F E → ℝ} {v : TotalSpace F E} :
    v ∈ gaugeSphereBundle ρ ↔ ρ v = 1 :=
  Iff.rfl

/-- The sphere bundle of a gauge lies in its disc bundle. -/
theorem gaugeSphereBundle_subset_gaugeDiscBundle (ρ : TotalSpace F E → ℝ) :
    gaugeSphereBundle ρ ⊆ gaugeDiscBundle ρ :=
  fun _ hv ↦ (mem_gaugeSphereBundle.1 hv).le

variable (F E) [∀ b, NormedAddCommGroup (E b)]

end Sets

section Pairs

variable {B : Type w} {F : Type*} {E : B → Type w}
  [∀ b, NormedAddCommGroup (E b)] [TopologicalSpace (TotalSpace F E)]

/-- The disc-sphere pair `(D_ρ(E), S_ρ(E))` of a function `ρ` on the total space of a bundle. -/
abbrev gaugeDiscSpherePair (ρ : TotalSpace F E → ℝ) : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of (TotalSpace F E)) (gaugeSphereBundle_subset_gaugeDiscBundle ρ)

end Pairs

section Gauge

variable {B : Type w} {F : Type*} {E : B → Type w} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)]

/-- A **fibre gauge** on a bundle of real vector spaces: a continuous function `ρ` on the total
space which is positively homogeneous on each fibre, `ρ (t • v) = t * ρ v` for `t ≥ 0`, and positive
off the zero section. It is in particular nonnegative and vanishes exactly on the zero section
(`TauCeti.IsFiberGauge.nonneg`, `TauCeti.IsFiberGauge.eq_zero_iff`). A continuous fibre norm is one
(`TauCeti.isFiberGauge_norm`); no triangle inequality is required. -/
structure IsFiberGauge (ρ : TotalSpace F E → ℝ) : Prop where
  continuous : Continuous ρ
  smul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (v : TotalSpace F E) :
    ρ (TotalSpace.mk' F v.proj (t • v.snd)) = t * ρ v
  pos {v : TotalSpace F E} (hv : v.snd ≠ 0) : 0 < ρ v

namespace IsFiberGauge

variable {ρ : TotalSpace F E → ℝ} (hρ : IsFiberGauge ρ)
include hρ

end IsFiberGauge

variable {ρ : TotalSpace F E → ℝ} (hρ : IsFiberGauge ρ)

end Gauge

section Subsingleton

variable {B : Type w} [TopologicalSpace B] {F : Type*} [TopologicalSpace F] [Subsingleton F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [FiberBundle F E]

end Subsingleton

section Proj

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F]
  (E : B → Type uE) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [FiberBundle F E]

end Proj

section ProjectionToBase

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [FiberBundle F E]

end ProjectionToBase


section Neg

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type uE) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, NormedSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

variable {F E}

end Neg

section Closed

variable {B : Type w} (F : Type*) (E : B → Type w)
  [∀ b, NormedAddCommGroup (E b)] [TopologicalSpace (TotalSpace F E)] [ContinuousFiberNorm F E]

end Closed

section Proper

variable (𝕜 : Type*) [RCLike 𝕜] {B : Type w} [TopologicalSpace B] (F : Type*)
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] (E : B → Type w)
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace 𝕜 (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContinuousFiberNorm F E]

include 𝕜

end Proper

section ProperFibre

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜] {B : Type w}
  [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] (E : B → Type w) [∀ b, NormedAddCommGroup (E b)]
  [∀ b, NormedSpace 𝕜 (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E]

include 𝕜

end ProperFibre

section Compact

variable {B : Type w} [TopologicalSpace B] {F : Type*} [TopologicalSpace F] {E : B → Type w}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

end Compact

section GaugePair

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ρ : TotalSpace F E → ℝ} (hρ : IsFiberGauge ρ)

/-! ### The disc bundle and the base -/

end GaugePair

section Norm

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  (hnorm : Continuous fun v : TotalSpace F E ↦ ‖v.snd‖)

section Cohomology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*}
  [Ring k] [Linear k C] {M : C}

variable (R k M)

end Cohomology

end Norm

end TauCeti
