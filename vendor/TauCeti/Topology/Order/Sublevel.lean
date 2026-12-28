/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Order/Sublevel.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Coherent
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Topology.Category.TopPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Coherent
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Sublevels of real functions

If a real function has a unique global minimum and one compact sublevel strictly above it,
then sufficiently small sublevels lie in any prescribed neighbourhood of the minimum
(`TauCeti.exists_pos_sublevel_subset_of_unique_min`). More generally, if `f` is strictly positive
outside a set `A` and one positive sublevel `{f ≤ a}` is compact with `f` continuous on it, every
neighbourhood of `A` contains a positive sublevel `{f ≤ δ}`
(`TauCeti.exists_pos_sublevel_subset_of_isCompact_of_mem_nhdsSet`, and on a compact space
`TauCeti.exists_pos_sublevel_subset_of_mem_nhdsSet`). This allows local descriptions near `A` to
describe whole sublevels; continuity is needed only on the one compact sublevel, not on the entire
space. Similarly, if a superlevel `{w ≥ -δ}` of a continuous `w` is compact, a closed set avoiding
the zero level of `w` avoids a whole band `{|w| ≤ η}` around it
(`TauCeti.exists_forall_abs_le_notMem`).

The local counterpart concerns a strict local minimum `x` of a function `f` continuous near `x`
on a locally compact Hausdorff space: for every neighbourhood `U` of `x`, a preconnected set
through a point `y` close to `x`, on which `f` stays at most `f y`, lies in `U`
(`TauCeti.eventually_forall_isPreconnected_subset_of_strictLocalMin`). The trajectories of a
dynamical system along which `f` does not increase are such sets, so this is the topological core
of Lyapunov stability.

Conversely, restricting a function to a set `S` which is not closed can destroy compactness of
sublevels: if `S` accumulates at a point `p ∉ S` with `f p < r`, then `{x ∈ S | f x ≤ r}` is not
compact (`TauCeti.not_isCompact_inter_preimage_Iic`). A compact sublevel `{f ≤ b}`, on which `f`
is lower semicontinuous, lies strictly above some value `a < b`, whose sublevel is then empty
(`IsCompact.exists_lt_forall_lt_of_sublevel`).

Along levels `a i` unbounded above, the sublevels `{f ≤ a i}` cover the space
(`TauCeti.iUnion_sublevel_eq_univ`), and when `f` is continuous each point lies in the open
sublevel `{f < a i}` for some `i`, so the space carries the topology coherent with the sublevels
(`TauCeti.isCoherentWith_range_sublevel`). This is what lets maps and homotopies defined on an
exhausting sequence of sublevels, such as the regular sublevels of a proper function, be glued
into maps and homotopies of the whole space.

If a continuous motion of the space lowers `f` at unit speed through the band `a ≤ f ≤ b`, then
following it until the level `a` is reached retracts the sublevel `{f ≤ b}` onto `{f ≤ a}`, by a
homotopy fixing `{f ≤ a}` pointwise (`TauCeti.exists_sublevelDeformation_of_apply_eq_sub`); here
`TauCeti.sublevelInclusion` is the inclusion of `{f ≤ a}` into `{f ≤ b}`, a closed embedding when
`f` is continuous (`TauCeti.isClosedEmbedding_sublevelInclusion`), and when `f ≤ b` everywhere the
sublevel `{f ≤ b}` is homeomorphic to the whole space (`TauCeti.sublevelHomeomorphUniv`), so
`TauCeti.sublevelInclusion` composed with `TauCeti.sublevelHomeomorphUniv` is the subtype inclusion
(`TauCeti.coe_sublevelHomeomorphUniv_comp_sublevelInclusion`,
`TauCeti.sublevelInclusion_comp_sublevelHomeomorphUniv`). This is the topological half
of the deformation of sublevels across a band without critical points, where the motion is the
flow of a vector field `X` with `df(X) = -1` on the band. With its codomain restricted to the
points of `{f ≤ b}` at which `f ≤ a`, `TauCeti.sublevelInclusion` is
`TauCeti.sublevelInclusionHomeomorph`, a homeomorphism. The level `f⁻¹(c)` includes into the
sublevel `{f ≤ c}` by `TauCeti.levelInclusion`, and an open sublevel `{f < c}` includes onto the
complement of its range (`TauCeti.range_inclusion_eq_compl_range_levelInclusion`). The sublevels
form the topological pair
`TauCeti.sublevelPair f : ({f ≤ b}, {f ≤ a})`, whose relative homology measures the change in
topology across the band; for `a ≤ a'` and `b ≤ b'` it includes into `({f ≤ b'}, {f ≤ a'})` by
`TauCeti.sublevelPairInclusion`. The band itself, relative to its lower level, is the pair
`TauCeti.bandPair f : (f⁻¹[a, b], f⁻¹(a))`, which includes into the sublevel pair by
`TauCeti.bandPairInclusion`; when `f⁻¹[a, b]` is a cobordism between regular levels, this is the
cobordism relative to its incoming boundary. Relative to its upper level, the band is the pair
`TauCeti.upperBandPair f : (f⁻¹[a, b], f⁻¹(b))`, the cobordism relative to its outgoing boundary;
negating `f` exchanges the two (`TauCeti.bandPair_neg`). All sublevels together form the functor
`TauCeti.sublevelFunctor f` from the levels to spaces, with the cocone `TauCeti.sublevelCocone f`
of their inclusions into `X`. Along levels tending to infinity the sublevels cover `X`
(`TauCeti.iUnion_sublevel_eq_univ_of_tendsto`), and for continuous `f` the topology of `X` is
coherent with them (`TauCeti.isCoherentWith_range_sublevel_of_tendsto`).

A continuous map `g : X → X'` with `f' ∘ g ≤ f`, such as a homeomorphism with `f = f' ∘ g`,
carries sublevels into sublevels, so it induces maps of sublevel pairs
`TauCeti.sublevelPairMap g : ({f ≤ b}, {f ≤ a}) ⟶ ({f' ≤ b}, {f' ≤ a})`. These are functorial
(`TauCeti.sublevelPairMap_id`, `TauCeti.sublevelPairMap_comp`) and commute with the inclusions of
sublevel pairs (`TauCeti.sublevelPairInclusion_comp_sublevelPairMap`). So a homeomorphism
`σ : X ≃ₜ X'` induces an isomorphism of sublevel pairs
`({f' ∘ σ ≤ b}, {f' ∘ σ ≤ a}) ≅ ({f' ≤ b}, {f' ≤ a})` (`TauCeti.sublevelPairIsoOfHomeomorph`).

If the motion is a flow along whose lines `f` never increases, then its time-`(b - a)` map carries
`{f ≤ b}` exactly onto `{f ≤ a}` (`Flow.apply_le_iff_of_apply_eq_sub`), and, when `f`
strictly decreases along flow lines starting on the level `a`, the level `f⁻¹(b)` exactly onto
`f⁻¹(a)` (`Flow.apply_eq_iff_of_apply_eq_sub`). This is the topological half of the
homeomorphism between the sublevels on either side of a band without critical points.

Under the same hypotheses the band `f⁻¹[a, b]` is homeomorphic to `f⁻¹(a) × [a, b]` by a
homeomorphism preserving the value of `f` (`Flow.bandHomeomorph`): a point of the band is sent to
the point where its flow line meets the level `a`, together with its value. Inside the band the
flow moves `f` at unit speed backwards in time as well (`Flow.apply_eq_sub_of_mem_Icc`). On the
open superlevel `V = {a < f}`, pushing the level `f⁻¹(a)` up into a collar `f⁻¹[a, s]` along the
flow is a homotopy equivalence to the sublevel `f⁻¹(a, s]` of `V`
(`Flow.exists_homotopyEquiv_level_sublevel`), and pushing the bottom of the collar back down is a
homotopy equivalence from the sublevel `f⁻¹(a, b]` of `V` to the band `f⁻¹[a, b]`
(`Flow.exists_homotopyEquiv_sublevel_band`).

Along an inducing map `j : M → X` whose range contains a band `F⁻¹[a, b]`, compactness of the
band pulls back to the band of `F ∘ j` (`Topology.IsInducing.isCompact_comp_preimage_Icc`).
-/

public section

open Set Topology

universe u

namespace TauCeti

/-- The sublevels `{f ≤ a}` of `f` increase with `a`. -/
theorem sublevel_mono {X β : Type*} [Preorder β] (f : X → β) :
    Monotone fun a : β ↦ {x | f x ≤ a} :=
  fun _ _ hab ↦ ofPred_subset_ofPred.2 fun _ hx ↦ hx.trans hab

open Filter in
/-- The sublevels `{f ≤ a k}` along levels `a k` tending to infinity cover `X`. -/
theorem iUnion_sublevel_eq_univ_of_tendsto {X ι β : Type*} [Preorder β] (f : X → β)
    {l : Filter ι} [l.NeBot] {a : ι → β} (ha : Tendsto a l atTop) :
    ⋃ k, {x | f x ≤ a k} = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.2 (ha.eventually_ge_atTop (f x)).exists

open Filter Topology in
/-- For continuous `f`, the space carries the topology coherent with the sublevels `{f ≤ a k}`
along levels `a k` tending to infinity: every point has one of them as a neighbourhood. -/
theorem isCoherentWith_range_sublevel_of_tendsto {X ι β : Type*} [TopologicalSpace X]
    [LinearOrder β] [TopologicalSpace β] [ClosedIciTopology β] {f : X → β}
    (hf : Continuous f) {l : Filter ι} [l.NeBot] {a : ι → β} (ha : Tendsto a l atTop) :
    IsCoherentWith (range fun k ↦ {x | f x ≤ a k}) := .of_nhds fun x ↦ by
  by_cases hx : ∃ k, f x < a k
  · -- Then the open set `{f < a k}` is a neighbourhood of `x` inside `{f ≤ a k}`.
    obtain ⟨k, hk⟩ := hx
    exact ⟨_, ⟨k, rfl⟩, mem_of_superset ((isOpen_Iio.preimage hf).mem_nhds hk)
      fun _ hy ↦ le_of_lt hy⟩
  -- Otherwise no level exceeds `f x`, so `f x` is the largest value of `f`, and the sublevel at a
  -- level `a k ≥ f x` is the whole space.
  obtain ⟨k, hk⟩ := (ha.eventually_ge_atTop (f x)).exists
  refine ⟨_, ⟨k, rfl⟩, mem_of_superset univ_mem fun y _ ↦ ?_⟩
  obtain ⟨j, hj⟩ := (ha.eventually_ge_atTop (f y)).exists
  exact hj.trans ((not_lt.1 fun h ↦ hx ⟨j, h⟩).trans hk)

/-- The inclusion `{f ≤ a} → {f ≤ b}` of sublevels of `f`, for `a ≤ b`. -/
def sublevelInclusion {X β : Type*} [TopologicalSpace X] [Preorder β] (f : X → β) (a b : β)
    (hab : a ≤ b) : C({x | f x ≤ a}, {x | f x ≤ b}) :=
  ContinuousMap.inclusion (sublevel_mono f hab)

@[simp]
theorem coe_sublevelInclusion_apply {X β : Type*} [TopologicalSpace X] [Preorder β] (f : X → β)
    {a b : β} (hab : a ≤ b) (x : {x | f x ≤ a}) : (sublevelInclusion f a b hab x : X) = x :=
  (rfl)

/-- The inclusion `{f ≤ a} → {f ≤ b}` of sublevels is the inclusion of sets. -/
theorem sublevelInclusion_eq_inclusion {X β : Type*} [TopologicalSpace X] [Preorder β]
    (f : X → β) {a b : β} (hab : a ≤ b) :
    sublevelInclusion f a b hab =
      ContinuousMap.inclusion (ofPred_subset_ofPred.2 fun _ hx ↦ hx.trans hab) :=
  (rfl)

/-- The range of the inclusion `{f ≤ a} → {f ≤ b}` consists of the points of `{f ≤ b}` at which
`f ≤ a`. -/
theorem range_sublevelInclusion {X β : Type*} [TopologicalSpace X] [Preorder β] (f : X → β)
    {a b : β} (hab : a ≤ b) :
    range (sublevelInclusion f a b hab) = ((↑) ⁻¹' {x | f x ≤ a} : Set {x | f x ≤ b}) :=
  range_inclusion (sublevel_mono f hab)

/-- For continuous `f`, the inclusion `{f ≤ a} → {f ≤ b}` of sublevels is a closed embedding. -/
theorem isClosedEmbedding_sublevelInclusion {X β : Type*} [TopologicalSpace X] [Preorder β]
    [TopologicalSpace β] [ClosedIicTopology β] {f : X → β} (hf : Continuous f) {a b : β}
    (hab : a ≤ b) : Topology.IsClosedEmbedding (sublevelInclusion f a b hab) :=
  .inclusion (sublevel_mono f hab)
    ((isClosed_Iic.preimage hf).preimage continuous_subtypeVal)

/-- The sublevel pair `({f ≤ b}, {f ≤ a})` of a function `f` for `a ≤ b`, as a pair of subspaces
of `X`. -/
abbrev sublevelPair {X : Type*} [TopologicalSpace X] {β : Type*} [Preorder β] (f : X → β)
    {a b : β} (hab : a ≤ b) : TopPair :=
  TopPair.ofInclusion (X := TopCat.of X) (sublevel_mono f hab)

section SublevelPairMap

open CategoryTheory

variable {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X'] {β : Type*} [Preorder β]
  {f : X → β} {f' : X' → β}

end SublevelPairMap

section Neg

variable {X : Type*} [TopologicalSpace X] {β : Type*} [AddCommGroup β] [PartialOrder β]
  [IsOrderedAddMonoid β] (f : X → β)

end Neg

section Functor

open CategoryTheory Limits

variable {X : Type u} [TopologicalSpace X] {β : Type*} [Preorder β] (f : X → β)

end Functor

/-- **Deformation of sublevels along a unit-speed descent.** Let `φ t` be a continuous motion of
`X`, with `φ 0` the identity, which lowers `f` at unit speed through the band `a ≤ f ≤ b`: if
`f x ≤ b` and `f x - t ≥ a` with `t ≥ 0`, then `f (φ t x) = f x - t`. Moving each point of
`{f ≤ b}` for the time `max (f x - a) 0`, which brings it to the level `a` if `a ≤ f x` and leaves
it fixed if `f x ≤ a`, is a retraction `r` of `{f ≤ b}` onto `{f ≤ a}`, and moving it only part of
the way is a homotopy from the inclusion of `r` to the identity fixing `{f ≤ a}` pointwise. -/
theorem exists_sublevelDeformation_of_apply_eq_sub {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (φ : ℝ → X → X)
    (hφ : Continuous (Function.uncurry φ)) (hφ0 : ∀ x, φ 0 x = x)
    (hφf : ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t) :
    ∃ r : C({x | f x ≤ b}, {x | f x ≤ a}),
      (∀ x, (r x : X) = φ (max (f x - a) 0) x) ∧
      (∀ x, r (sublevelInclusion f a b hab x) = x) ∧
      Nonempty (ContinuousMap.HomotopyRel
        ((sublevelInclusion f a b hab).comp r)
        (ContinuousMap.id _) {x | f x ≤ a}) := by
  -- Each point of `{f ≤ b}` needs the time `τ x = max (f x - a) 0` to reach `{f ≤ a}`.
  set τ : X → ℝ := fun x ↦ max (f x - a) 0
  have hτ : Continuous τ := (hf.sub continuous_const).max continuous_const
  have hτ0 : ∀ x, f x ≤ a → τ x = 0 := fun x hx ↦ max_eq_right (by linarith)
  have hfφ : ∀ x, f x ≤ b → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f (φ (s * τ x) x) = f x - s * τ x := by
    intro x hx s hs0 hs1
    by_cases hxa : f x ≤ a
    · simp [hτ0 x hxa, hφ0]
    · have hτx : τ x = f x - a := max_eq_left (by linarith)
      refine hφf x _ (by rw [hτx]; nlinarith) ?_ hx
      rw [hτx]
      nlinarith
  have hra : ∀ x : {x | f x ≤ b}, φ (τ x.val) x.val ∈ {x | f x ≤ a} := fun x ↦ by
    have h := hfφ x.val x.property 1 zero_le_one le_rfl
    rw [one_mul] at h
    rw [mem_ofPred_eq, h]
    linarith [le_max_left (f x.val - a) 0]
  obtain ⟨r, hr⟩ : ∃ r : C({x | f x ≤ b}, {x | f x ≤ a}), ∀ x, (r x : X) = φ (τ x.val) x.val :=
    ⟨⟨fun x ↦ ⟨φ (τ x.val) x.val, hra x⟩,
      (hφ.comp ((hτ.comp continuous_subtypeVal).prodMk continuous_subtypeVal)).subtype_mk _⟩,
      fun _ ↦ rfl⟩
  refine ⟨r, hr, fun x ↦ Subtype.ext ?_, ⟨?_⟩⟩
  · simp [hr, hτ0 x.val x.property, hφ0]
  have hHb : ∀ p : unitInterval × {x | f x ≤ b},
      φ ((1 - (p.1 : ℝ)) * τ p.2.val) p.2.val ∈ {x | f x ≤ b} := fun p ↦ by
    have h := hfφ p.2.val p.2.property (1 - p.1)
        (by linarith [p.1.property.2]) (by linarith [p.1.property.1])
    have hb : f p.2.val ≤ b := p.2.property
    have : 0 ≤ (1 - (p.1 : ℝ)) * τ p.2.val := mul_nonneg
        (by linarith [p.1.property.2]) (le_max_right _ _)
    rw [mem_ofPred_eq, h]
    linarith
  have hx : Continuous fun p : unitInterval × {x | f x ≤ b} ↦ (p.2 : X) :=
    continuous_subtypeVal.comp continuous_snd
  exact
    { toFun := fun p ↦ ⟨φ ((1 - (p.1 : ℝ)) * τ p.2.val) p.2.val, hHb p⟩
      continuous_toFun := (hφ.comp (((continuous_const.sub
        (continuous_subtypeVal.comp continuous_fst)).mul (hτ.comp hx)).prodMk hx)).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext <| by simp [hr]
      map_one_left := fun x ↦ Subtype.ext <| by simp [hφ0]
      prop' := fun t x hx ↦ Subtype.ext <| by simp [hr, hτ0 x.val hx, hφ0] }

end TauCeti

namespace IsCompact

end IsCompact

namespace Topology.IsInducing

end Topology.IsInducing

namespace Flow

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {a b : ℝ} (φ : Flow ℝ X)

variable (hf : Continuous f) (hanti : ∀ x, AntitoneOn (fun t ↦ f (φ t x)) (Ici 0))
  (hφf : ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t)
  (hφa : ∀ x t, f x = a → 0 < t → f (φ t x) < a)

end Flow
