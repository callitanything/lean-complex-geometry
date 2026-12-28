/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Modified copy of TauCeti/Topology/Frontier.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Topology.Closure

/-!
# Elementary frontier lemmas

Facts about `frontier` that carry no structure of their own: straddling, splitting a domain in
two, clinging to it from inside, and the frontier of an image.
Each is the topological core of a step that a boundary argument would otherwise carry out inside
a concrete space. The list is open-ended; nothing below depends on how many entries it has.

Also recorded here is the sublevel-set lemma `TauCeti.exists_isOpen_subset_pos_forall_frontier_le`:
if `u` and `w` are continuous on the closure of an open set `Ω`, `w` lies below `u` on the frontier
of `Ω` and above it at a point of `Ω`, then `Ω ∩ {u < w}` is an open subset of `Ω` whose closure
lies in `Ω` and on whose frontier `w ≤ u`. Its variant
`TauCeti.le_of_mem_frontier_inter_preimage_Ioi` needs no strict inequality and no continuity on the
closure: if `f` is continuous on an open set `U` and `f ≤ a` on `frontier U`, then `f ≤ a` on the
frontier of the superlevel set `U ∩ {a < f}`.

## A connected set that straddles a set meets its frontier

A preconnected set that meets both a set `V` and its complement must meet `frontier V`: it cannot
cross from the inside of `V` to the outside without touching the boundary. This is the
intermediate-value principle in its purely topological form, and it is the mechanism by which a
*path* leaving a set produces a *boundary point* of that set.

Mathlib records the two extreme cases — `frontier_eq_empty_iff` and `nonempty_frontier_iff` say
that in a preconnected *space* the frontier of `V` is empty exactly when `V` is `∅` or `univ` — but
not this relative form, which is the one an argument along a segment or a path needs. No hypothesis
is placed on `V`; only preconnectedness of the straddling set is used.

The proof is the standard clopen argument: the complement of `frontier V` is the disjoint union of
the two open sets `interior V` and `interior Vᶜ` (`compl_frontier_eq_union_interior`), so a
preconnected set avoiding the frontier lies inside one of them, and then it misses `V` entirely or
is contained in `V` entirely.

## Where the boundary of the image of one side of a split domain can lie

Split a set `U` into two pieces `s` and `t` that a map `f` sends to *disjoint open* sets, plus a
remainder `u`. Then `frontier (f '' s) ⊆ f '' u ∪ frontier (f '' U)`
(`TauCeti.frontier_image_subset_image_union_frontier_image`): the boundary of the image of one side
consists of images of the remainder — the cut — and of boundary points of the whole image, and of
nothing else.

The proof is a three-way case split. A point `p` of `frontier (f '' s)` lies in `closure (f '' U)`,
so if it is not on `frontier (f '' U)` it is a value `f w` with `w` in one of the three covering
sets. It cannot come from `s`, since `f '' s` is open and therefore disjoint from its own frontier;
and it cannot come from `t`, since `f '' t` is then an open neighbourhood of `p`, which must meet
`f '' s`, contradicting disjointness of the two images. So `w ∈ u`.

The source carries no topology; the sides enter topologically only through their images, which are
asked to be open and disjoint, and that is all the argument uses of them. What is asked of the
sides themselves is purely set-theoretic: `s ⊆ U` and the covering `U ⊆ s ∪ t ∪ u`. In particular
`t` need not lie in `U`, and neither side need be open or disjoint from the other. A consumer whose
map is open and injective on two disjoint open sides supplies both image hypotheses, as the
conformal one below does through the open mapping theorem and `Disjoint.image`.

## What a set's frontier sees of a subset

A subset `A` of a set `V` cannot reach `frontier V` except through its own frontier:

> `frontier V ∩ closure A = frontier V ∩ frontier A`

(`TauCeti.frontier_inter_closure_eq_frontier_inter_frontier`). The reason is that `closure A` is
`A ∪ frontier A`, and a point of `A` on `frontier V` is already on `frontier A`: it is adherent to
`A` and, since `interior A ⊆ interior V`, it is not interior to `A`. So the part of `frontier V`
that `A` clings to has two interchangeable descriptions — as the reach of `closure A`, and as the
meeting of two frontiers. The first is the one an argument about limits of points of `A` produces;
the second is the one a diameter estimate consumes, `frontier` being where the estimates of a
domain-splitting argument live.

## A local defining function takes its boundary value on the frontier

If, on an open set `U`, a set `D` is the superlevel set `{a ≤ f}` of a function `f` with values in
a linear order with closed order topology, then `f x = a` at every frontier point `x ∈ U` of `D`
at which `f` is continuous (`TauCeti.eq_of_mem_frontier_of_mem_iff_le`). Where `a < f x`,
continuity puts a whole neighbourhood of `x` in `D`, so `x` is interior to `D`; where `f x < a`, it
puts a whole neighbourhood of `x` outside `D`, so `x` is not adherent to `D`. Neither `D` nor `f`
needs any further hypothesis: `D` need not be closed, and `f` need only be continuous at `x`.

## Consumers

The straddling, splitting and clinging lemmas serve Carathéodory's boundary correspondence for
conformal maps. The first does so through `TauCeti/Analysis/Normed/Module/DiamFrontier.lean`: a
ray leaving a bounded set crosses its frontier, which is what makes the frontier of such a set as
wide as the set itself. The second is the splitting step of
`TauCeti/Analysis/Complex/Conformal/CutDiameter.lean`, where `s` and `t` are the two sides of a
circular crosscut of a domain and `u` is the crosscut arc. The third is what lets
`TauCeti/Analysis/Complex/Conformal/ClusterSet.lean` identify the boundary piece that one side of
such a crosscut cuts off, whose description as a union of cluster sets is naturally a statement
about a closure. The image lemma is used quite differently, for a partial homeomorphism of a real
coordinate space. Nothing here is specific to any of those uses; no lemma mentions a metric,
let alone a holomorphic map.

## Main results

* `IsPreconnected.inter_frontier_nonempty` — a preconnected set meeting both a set and its
  complement meets the frontier of that set.
* `IsPreconnected.subset_of_disjoint_frontier` — a preconnected set that meets a set and misses its
  frontier lies in that set.
* `TauCeti.frontier_image_subset_image_union_frontier_image` — for a set split into two sides with
  disjoint open images plus a remainder, the frontier of the image of the side lying in that set
  lies on the image of the remainder and on the frontier of the image of the whole.
* `TauCeti.frontier_inter_closure_eq_frontier_inter_frontier` — the frontier of a set meets the
  closure of a subset exactly where it meets that subset's frontier.
* `TauCeti.closure_subset_interior_of_subset_of_disjoint_frontier` — the closure of a subset
  lies in the larger set's interior when the two frontiers are disjoint.
* `IsClosed.forall_mem_of_forall_mem_closure_interior` — a property holds on a closed set once
  it holds on its frontier and follows, on the closure of its interior, from holding on the
  frontier of its interior.
* `TauCeti.frontier_image_subset_of_closure_subset` — for an open map whose image closure adds at
  most a set `t`, the frontier of an image lies on the image of the frontier, together with `t`.
* `IsOpenMap.isClosed_preimage_iff_disjoint_frontier` — the preimage of an open set under a
  continuous open map is closed exactly when the range is disjoint from its frontier.
* `TauCeti.le_of_mem_frontier_inter_preimage_Ioi` — a function continuous on an open set and at most
  `a` on its frontier is at most `a` on the frontier of its superlevel set `{a < f}` in that set.
* `TauCeti.eq_of_mem_frontier_of_mem_iff_le` — a function whose superlevel set `{a ≤ f}` agrees
  with a set on an open set takes the value `a` at the frontier points of the set in that open
  set where it is continuous.
* `TauCeti.nonneg_of_forall_abs_le_frontier` — a bound for the absolute value of a function on the
  frontier of a nonempty compact set in a preconnected noncompact space is nonnegative.
* `IsOpen.frontier_sdiff_of_isClosed` — the frontier of an open set with a closed subset removed.
* `IsOpen.frontier_sdiff_biUnion` — the frontier of an open set with finitely many
  pairwise-disjoint closed subsets removed.
-/

public section

namespace TauCeti

open Set

section Straddle

variable {X : Type*} [TopologicalSpace X] {S V : Set X}

/-- **A preconnected set missing the frontier lies in the interior or in the exterior.** If `S` is
preconnected and disjoint from `frontier V`, then `S ⊆ interior V` or `S ⊆ (closure V)ᶜ`. -/
theorem _root_.IsPreconnected.subset_interior_or_subset_compl_closure (hS : IsPreconnected S)
    (h : Disjoint S (frontier V)) : S ⊆ interior V ∨ S ⊆ (closure V)ᶜ := by
  have hsub : S ⊆ interior V ∪ interior Vᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun x hx hxf => h.le_bot ⟨hx, hxf⟩
  rw [interior_compl] at hsub
  exact hS.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left (interior_subset.trans subset_closure)) hsub

/-- **A preconnected set that meets both a set and its complement meets its frontier.** If `S` is
preconnected and contains a point of `V` and a point outside `V`, then `S` meets `frontier V`.

Nothing is assumed about `V`; a preconnected set missing the frontier is confined to the interior
or to the exterior of `V` and therefore cannot straddle `V`. -/
theorem _root_.IsPreconnected.inter_frontier_nonempty (hS : IsPreconnected S)
    (h₁ : (S ∩ V).Nonempty) (h₂ : (S \ V).Nonempty) : (S ∩ frontier V).Nonempty := by
  by_contra hcon
  rcases hS.subset_interior_or_subset_compl_closure
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hcon)) with h | h
  · obtain ⟨x, hxS, hxV⟩ := h₂
    exact hxV (interior_subset (h hxS))
  · obtain ⟨x, hxS, hxV⟩ := h₁
    exact h hxS (subset_closure hxV)

/-- A preconnected set that meets `V` and misses its frontier lies in `V`: otherwise it would
straddle `V` and so meet `frontier V`. -/
theorem _root_.IsPreconnected.subset_of_disjoint_frontier (hS : IsPreconnected S)
    (hdisj : Disjoint S (frontier V)) (hmeet : (S ∩ V).Nonempty) : S ⊆ V := by
  by_contra h
  obtain ⟨p, hpS, hpf⟩ := hS.inter_frontier_nonempty hmeet (Set.not_subset.mp h)
  exact hdisj.le_bot ⟨hpS, hpf⟩

end Straddle

section ImageSplit

variable {X Y : Type*} [TopologicalSpace Y] {f : X → Y} {U s t u : Set X}

end ImageSplit

section Inside

variable {X : Type*} [TopologicalSpace X] {A V : Set X}

end Inside

section OpenImage

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {s : Set X}
  {t : Set Y}

end OpenImage

section SublevelBetween

variable {X : Type*} [TopologicalSpace X] {Ω : Set X} {u : X → ℝ}

end SublevelBetween

section SuperlevelSet

variable {X α : Type*} [TopologicalSpace X] [LinearOrder α] [TopologicalSpace α]
  [ClosedIicTopology α] {U : Set X} {f : X → α} {a : α} {x : X}

end SuperlevelSet

section DefiningFunction

open Filter Topology

variable {X α : Type*} [TopologicalSpace X] [LinearOrder α] [TopologicalSpace α]
  [OrderClosedTopology α] {D U : Set X} {f : X → α} {a : α} {x : X}

end DefiningFunction

section Bound

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [NoncompactSpace X]

end Bound

section FiniteHoles

variable {X ι : Type*} [TopologicalSpace X]

end FiniteHoles

end TauCeti
