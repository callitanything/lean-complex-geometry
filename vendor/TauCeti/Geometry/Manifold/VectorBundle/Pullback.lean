/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Pullback.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.VectorBundle.Trivialization
import Mathlib.Geometry.Manifold.PartitionOfUnity

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Topology.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.ContMDiff.Groupoid

/-!
# Regularity and functoriality of pullback bundles

A map into the total space of a pullback bundle is smooth exactly when its projection to the new
base and its lift to the original total space are smooth. This is the smooth analogue of the
initial-topology description of a pullback bundle. For sections, it says that a section `s` of
`f *ᵖ E` is smooth exactly when the map `x ↦ (f x, s x)` into the total space of `E` is
(`Bundle.Pullback.contMDiff_mk_iff`).

The criterion lets a map into a pullback bundle be checked without unfolding the pulled-back
trivializations. It is particularly useful for tangent maps whose base points agree through a
commuting square.

The criterion applies to fibre bundles with a normed model fibre; the fibres themselves need
only be nonempty topological spaces, without an additive or vector-space structure.

Along a local diffeomorphism `f`, regularity of sections can be read upstairs: a section `σ` of
`E` is `C^m` at `f x` exactly when its pullback `y ↦ σ (f y)`, a section of `f *ᵖ E`, is `C^m` at
`x` (`IsLocalDiffeomorphAt.contMDiffAt_section_iff_pullback`), and for a surjective local
diffeomorphism, such as the orbit projection of a free properly discontinuous action, a section
is `C^m` exactly when its pullback is (`IsLocalDiffeomorph.contMDiff_section_iff_pullback`).

The file also records the functoriality of Mathlib's pullback `f *ᵖ E` in `C^n` maps `f`, on its
own carrier. The canonical map `Pullback.lift f` to the total space of `E` is `C^n`
(`Bundle.Pullback.contMDiff_lift`), and a family of fibrewise maps inducing a `C^n` map of total
spaces pulls back along a `C^n` map to one that does too (`Bundle.Pullback.contMDiff_fiberwise`).
When the model fibre is finite-dimensional over a complete field `𝕜`, `TauCeti.bundleDiffeomorph`
and the fibre instances of `TauCeti.Topology.VectorBundle.Pullback` therefore make the pullback
`x ↦ e (f x)` of a `C^n` family `e` of fibrewise linear equivalences again a `C^n` bundle
equivalence. The pullback along the identity is `C^n` diffeomorphic to `E`
(`Bundle.Pullback.idDiffeomorph`), and the pullback along a composite `g ∘ f` to the iterated
pullback `f *ᵖ (g *ᵖ E)` (`Bundle.Pullback.compDiffeomorph`), whatever the regularity of the
maps pulled back along. Both comparisons are the identity on every fibre, so for vector bundles
they are fibrewise linear, and over a complex model at `n = ∞` they are holomorphic bundle
equivalences between holomorphic vector bundles, which Mathlib's `ContMDiffVectorBundle.pullback`
makes `f *ᵖ E` when `E` is one.

The local chart comparison `Bundle.Pullback.localTransport` is smooth on the common chart
domain. `Bundle.Pullback.exists_contMDiff_hom_map_smul_eq_cast` constructs a jointly smooth
`𝕜`-linear Hom field equal to the identity casts on any closed coincidence set of two
base maps. `Bundle.Pullback.contMDiff_fiberwise_comp_of_hom` gives its smooth total-space map
after smooth base change.

The native Hom section between two pullbacks by the same map is `Cⁿ` at a point exactly when its
original Hom field along that map is `Cⁿ` there, provided the map is `Cⁿ` at that point
(`Bundle.Pullback.contMDiffAt_hom_section_iff`, with the global form
`Bundle.Pullback.contMDiff_hom_section_iff`). This dictionary requires neither finite rank nor a
smooth bundle structure on the fibres.

For a field of fibrewise linear maps `A x : V (f x) → W (g x)` along two different maps, a `Cⁿ`
induced map `p ↦ (g p.proj, A p.proj p.snd)` from the total space of `f *ᵖ V` to that of `W`
gives `Cⁿ` coordinates `inCoordinates F V G W (f x₀) (f x) (g x₀) (g x) (A x)`, when the model
fibre of `V` is finite-dimensional (`Bundle.Pullback.contMDiffAt_inCoordinates_of_contMDiffAt`).
For tangent bundles these are the tangent coordinates `inTangentCoordinates` in which prescribed
ambient differentials along an embedding are stated.

The pullback of a `C^n` vector bundle along a `C^n` map `f`, given as an element of any
`ContinuousMapClass` rather than as a bundled `C^n` map, is a `C^n` vector bundle
(`Bundle.Pullback.contMDiffVectorBundle`). In particular this makes the pullback along the
underlying continuous map `(g : C(B', B))` of a bundled `C^n` map `g` a `C^n` vector bundle
(`ContMDiffVectorBundle.pullbackContinuousMap`), and the restriction of a `C^n` vector bundle to
an open subset, its pullback along the inclusion, a `C^n` vector bundle
(`Bundle.Pullback.contMDiffVectorBundle_opens`), as are the pullbacks of a `C^n` vector bundle
along the projections of a product (`Bundle.Pullback.contMDiffVectorBundle_fst`,
`Bundle.Pullback.contMDiffVectorBundle_snd`).

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 2 (induced bundles).
-/

public section

open Bundle
open scoped Manifold

namespace Bundle.Pullback

variable {𝕜 F EM EM' EX H H' HX B B' X K : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  [NormedAddCommGroup EM'] [NormedSpace 𝕜 EM']
  [NormedAddCommGroup EX] [NormedSpace 𝕜 EX]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace HX]
  {I : ModelWithCorners 𝕜 EM H} {I' : ModelWithCorners 𝕜 EM' H'}
  {IX : ModelWithCorners 𝕜 EX HX}
  [TopologicalSpace B] [ChartedSpace H B]
  [TopologicalSpace B'] [ChartedSpace H' B']
  [TopologicalSpace X] [ChartedSpace HX X]
  {E : B → Type*} [∀ x, Nonempty (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [FunLike K B' B] [ContinuousMapClass K B' B] {m n : WithTop ℕ∞}

/-- A map into a pullback bundle is `C^n` within a set at a point exactly when its base
projection and its lift to the original total space are `C^n` within that set there. -/
theorem contMDiffWithinAt_iff (f : K) {q : X → TotalSpace F ((f : B' → B) *ᵖ E)} {s : Set X}
    {x : X} (hf : ContMDiffAt I' I n f (q x).proj) :
    ContMDiffWithinAt IX (I'.prod 𝓘(𝕜, F)) n q s x ↔
      ContMDiffWithinAt IX I' n (fun y => (q y).proj) s x ∧
        ContMDiffWithinAt IX (I.prod 𝓘(𝕜, F)) n
          (fun y => Pullback.lift f (q y)) s x := by
  simp only [Bundle.contMDiffWithinAt_totalSpace_iff, trivializationAt,
    FiberBundle.pullback_trivializationAt', Trivialization.pullback_apply, Pullback.lift_proj]
  exact ⟨fun ⟨hq, hcoord⟩ => ⟨hq, hf.comp_contMDiffWithinAt x hq, hcoord⟩,
    fun ⟨hq, _, hcoord⟩ => ⟨hq, hcoord⟩⟩

/-- A map into a pullback bundle is `C^n` at a point exactly when its base projection and its
lift to the original total space are `C^n` there. -/
theorem contMDiffAt_iff (f : K) {q : X → TotalSpace F ((f : B' → B) *ᵖ E)} {x : X}
    (hf : ContMDiffAt I' I n f (q x).proj) :
    ContMDiffAt IX (I'.prod 𝓘(𝕜, F)) n q x ↔
      ContMDiffAt IX I' n (fun y => (q y).proj) x ∧
        ContMDiffAt IX (I.prod 𝓘(𝕜, F)) n
          (fun y => Pullback.lift f (q y)) x :=
  contMDiffWithinAt_iff f hf

/-- The canonical map `Pullback.lift f` from the total space of a pullback bundle to the original
total space is `C^n` at every point over which `f` is `C^n`. -/
theorem contMDiffAt_lift (f : K) {p : TotalSpace F ((f : B' → B) *ᵖ E)}
    (hf : ContMDiffAt I' I n f p.proj) :
    ContMDiffAt (I'.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F)) n (Pullback.lift f) p :=
  ((contMDiffAt_iff f hf).1 contMDiffAt_id).2

/-- The canonical map `Pullback.lift f` from the total space of a pullback bundle to the original
total space is `C^n` when `f` is. -/
theorem contMDiff_lift (f : K) (hf : ContMDiff I' I n f) :
    ContMDiff (I'.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F)) n
      (Pullback.lift f : TotalSpace F ((f : B' → B) *ᵖ E) → TotalSpace F E) :=
  fun p ↦ contMDiffAt_lift f (hf p.proj)

-- Specify the simp-normal identity map in the coercions, retaining the bundled bundle instance.
-- A type annotation alone leaves the original pullback type in the elaborated coercion.
noncomputable section

end

variable {EM'' H'' B'' : Type*} [NormedAddCommGroup EM''] [NormedSpace 𝕜 EM'']
  [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 EM'' H''}
  [TopologicalSpace B''] [ChartedSpace H'' B'']

end Bundle.Pullback

section HomSection

variable {𝕜 B X F G K EB HB EX HX : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] [TopologicalSpace HX]
  {IX : ModelWithCorners 𝕜 EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V W : B → Type*}
  [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, AddCommGroup (W b)] [∀ b, Module 𝕜 (W b)] [∀ b, TopologicalSpace (W b)]
  [∀ b, IsTopologicalAddGroup (W b)] [∀ b, ContinuousSMul 𝕜 (W b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  [FunLike K X B] [ContinuousMapClass K X B] {n : WithTop ℕ∞}

end HomSection

section HomAlongMaps

variable {𝕜 B C X F G K L EB HB EC HC EX HX : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EC] [NormedSpace 𝕜 EC] [TopologicalSpace HC]
  {IC : ModelWithCorners 𝕜 EC HC} [TopologicalSpace C] [ChartedSpace HC C]
  [NormedAddCommGroup EX] [NormedSpace 𝕜 EX] [TopologicalSpace HX]
  {IX : ModelWithCorners 𝕜 EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V : B → Type*} {W : C → Type*}
  [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ c, AddCommGroup (W c)] [∀ c, Module 𝕜 (W c)] [∀ c, TopologicalSpace (W c)]
  [∀ c, IsTopologicalAddGroup (W c)] [∀ c, ContinuousSMul 𝕜 (W c)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  [FunLike K X B] [ContinuousMapClass K X B] [FunLike L X C] [ContinuousMapClass L X C]
  {n : WithTop ℕ∞}

end HomAlongMaps

section ContMDiffVectorBundle

variable {𝕜 B B' F K EB HB EB' HB' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] [TopologicalSpace HB']
  {IB' : ModelWithCorners 𝕜 EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [FunLike K B' B] [ContinuousMapClass K B' B] {n : WithTop ℕ∞}

end ContMDiffVectorBundle


open Set Function FiberBundle
open scoped ContDiff Topology

namespace Bundle.Pullback

noncomputable section LocalTransport
variable {𝕜 EM HM M EP HP P F : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, IsScalarTower ℝ 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕜 F V]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [ContMDiffVectorBundle ∞ F V IM]
  (b₀ b₁ : C^∞⟮IP, P; IM, M⟯)
  (e : Trivialization F (π F V)) [e.IsLinear 𝕜] [e.IsLinear ℝ] [MemTrivializationAtlas e]

end LocalTransport

end Bundle.Pullback
