/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/ContinuousMap/Ascoli.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.MetricSpace.Antilipschitz

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Completion
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# The Arzelà–Ascoli theorem in `C(X, Y)`

Mathlib proves the Arzelà–Ascoli theorem for a family of functions viewed inside a space of
uniform convergence on a family of compact sets
(`ArzelaAscoli.isCompact_closure_of_isClosedEmbedding`), and shows that an equicontinuous set of
continuous maps that is compact for pointwise convergence is compact
(`ArzelaAscoli.isCompact_of_equicontinuous`).
This file states it directly for subsets of the space `C(X, Y)` of continuous maps with its
compact-open topology, which is the space of continuous curves when `X` is a compact interval,
and adds companion statements used for compactness and finite approximation of families of curves.

* An equicontinuous family in `C(X, Y)` whose values at each point lie in a common compact set has
  relatively compact range.
* If `Y` is complete, it is enough that the values are totally bounded at the points of a dense
  set `D ⊆ X`: equicontinuity spreads total boundedness from `D` to every point
  (`EquicontinuousWithinAt.totallyBounded_range_eval`), and completeness turns it into
  compactness of the closure.
* For an equicontinuous family into a complete locally compact target on a preconnected domain,
  total boundedness of the values at one parameter propagates to every parameter. When the
  domain is also compact, such a sequence has a uniformly convergent subsequence.
* An equicontinuous family with pointwise totally bounded values has finite uniform
  approximations on compact sets, with approximants drawn from the family itself.
* Conversely, on a weakly locally compact domain, a compact subset of `C(X, Y)` is equicontinuous.
* On an open subset `U` of a second-countable locally compact space, a sequence that is
  equicontinuous on `U` with pointwise relatively compact values has a subsequence converging
  locally uniformly on `U`. In particular this applies to maps that are Hölder on each compact
  subset of `U` with a common constant, and the limit inherits those Hölder bounds.
* A sequence of maps with values on a compact interval `[a, b]` in a compact subset of a
  pseudometric space, with a common modulus of continuity on `[a, b]`, has a subsequence
  converging uniformly on `[a, b]`.
* A sequence of continuous `1`-periodic loops in a compact subset of a pseudometric space, with a
  common modulus of continuity on `[0, 1]`, has a subsequence converging uniformly on `ℝ`. In
  particular the `1`-periodic `L`-Lipschitz loops in a compact set form a compact subset of
  `ℝ →ᵤ M`.
* A sequence of maps on `ℝ × ℝ` that are uniformly Lipschitz with values in a compact set on
  exhausting bands `[-Rₙ, Rₙ] × ℝ` has a subsequence converging locally uniformly on the plane.
  In particular, so do the translates `(s, t) ↦ u(s + σₙ, t)`, `σₙ → ∞`, of a Lipschitz map on a
  half-plane `s ≥ b` with values in a compact set.
* The `C`-Lipschitz maps `X → Y` whose value at a fixed point `x₀` lies in a closed set `K` form a
  compact subset of `C(X, Y)` when the closed `(C * dist x x₀)`-thickening of `K` is compact for
  every `x`, in particular when `Y` is proper and `K` is compact. For paths on `I`, compactness
  of the closed `C`-thickening suffices; for `K = {y}` this is the closed ball about `y`.
* For a compact target `Y` the condition at `x₀` can be dropped: the `C`-Lipschitz maps form a
  compact subset of `C(X, Y)`. When `X` is compact too, the pairs of such a map and a point from
  which it is antilipschitz with a fixed constant (`TauCeti.AntilipschitzWithFrom`, the global
  self-point floor at an anchor) form a compact set.

A common starting point supplies pointwise relative compactness for an equicontinuous sequence
when the target is complete and locally compact and the domain is compact and preconnected.
Local compactness of the target is needed. The curves `γₙ(t) = t • eₙ`, `t ∈ [0, 1]`, along the
standard basis vectors of `ℓ²` are `1`-Lipschitz and all start at `0`. Their endpoints `eₙ` stay
at distance at least `1` from each other, so no subsequence converges uniformly
(`TauCeti.exists_lipschitzWith_one_not_isCompact_closure_range`).

## Main results

* `ArzelaAscoli.isCompact_closure_range_of_equicontinuous`: equicontinuity and pointwise relative
  compactness give compact closure.
* `ArzelaAscoli.exists_strictMono_tendsto`: in a first-countable compact-open topology,
  an equicontinuous sequence with pointwise relatively compact values has a convergent
  subsequence.
* `EquicontinuousAt.exists_mem_nhds_isCompact_forall_apply_mem`: near a parameter with totally
  bounded values, an equicontinuous family has values in one compact set.
* `Equicontinuous.totallyBounded_range_eval_of_totallyBounded`: on a preconnected domain, one
  totally bounded fiber suffices for a complete locally compact target.
* `Equicontinuous.exists_tendstoUniformly_subseq_of_totallyBounded`: on a compact preconnected
  domain, an equicontinuous sequence into a complete locally compact pseudometric space with one
  totally bounded fiber has a uniformly convergent subsequence.
* `Equicontinuous.exists_tendstoUniformlyOn_Icc_subseq_of_fixed_endpoints`: fixed-endpoint
  equicontinuous paths into a complete locally compact metric space have a uniformly convergent
  subsequence on the closed interval with a continuous extension preserving the endpoints.
* `EquicontinuousOn.exists_finite_approx_of_isCompact`: finite uniform approximation on a compact
  set by members of the family.
* `ContinuousMap.isClosedEmbedding_toUniformOnFunIsCompact`: `C(X, Y)` is a closed subspace of
  the space of functions with the topology of uniform convergence on compacts.
* `ArzelaAscoli.isCompact_closure_of_equicontinuous_of_totallyBounded`: for a complete target,
  total boundedness of the values at the points of a dense set suffices.
* `ArzelaAscoli.totallyBounded_range_mkOfCompact_of_equicontinuous`: on a compact space, an
  equicontinuous and pointwise totally bounded family into a pseudometric space has totally bounded
  range in `X →ᵇ Y`.
* `IsCompact.equicontinuous`: a compact set of continuous maps on a weakly locally compact space
  is equicontinuous.
* `EquicontinuousOn.exists_strictMono_tendstoLocallyUniformlyOn`: a locally uniformly convergent
  subsequence of a sequence that is equicontinuous on an open set.
* `TauCeti.exists_strictMono_tendsto_of_lipschitzWith_one`: a pointwise convergent subsequence
  of 1-Lipschitz maps on `ℝ≥0` into a proper space with a common value at zero.
* `TauCeti.exists_tendstoUniformly_subseq_of_periodic_of_modulus`: Arzelà–Ascoli for periodic
  loops with a common modulus of continuity.
* `TauCeti.isCompact_setOf_periodic_lipschitzWith`: the `1`-periodic `L`-Lipschitz loops in a
  compact set are compact for uniform convergence on `ℝ`.
* `TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_holderOnWith`: Arzelà–Ascoli for families
  with a common Hölder bound on each compact subset of an open set.
* `TauCeti.exists_subseq_tendstoLocallyUniformly_of_lipschitzOnWith`: Arzelà–Ascoli for maps that
  are uniformly Lipschitz with values in a compact set on exhausting bands of the plane.
* `TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn`: an equicontinuous
  sequence of maps on an open subset of a second-countable locally compact space, with values at
  each point in a compact set, has a locally uniformly convergent subsequence, with a limit
  continuous on that subset.
* `TauCeti.exists_subseq_tendstoLocallyUniformly_of_lipschitzOnWith_closedBall`: Arzelà–Ascoli
  for uniformly Lipschitz maps with values in a compact set on exhausting discs of the plane.
* `TauCeti.exists_subseq_tendstoLocallyUniformly_comp_add`: translates `u(s + σₙ, t)`, `σₙ → ∞`,
  of a Lipschitz map on a half-plane `s ≥ b` with values in a compact set have a locally
  uniformly convergent subsequence.
* `TauCeti.exists_subseq_tendstoLocallyUniformly_comp_add_of_lipschitzWith`: translates
  `uₙ(s + σₙ, t)` of uniformly Lipschitz maps with values in a compact set, by arbitrary shifts,
  have a locally uniformly convergent subsequence.
* `TauCeti.isCompact_setOf_lipschitzWith_apply_mem`: for a proper target, uniformly Lipschitz
  maps whose value at a fixed point lies in a compact set form a compact set, with
  `TauCeti.isCompact_setOf_lipschitzWith_apply_mem_of_forall_isCompact_cthickening` its form for
  a closed set with compact closed thickenings and
  `TauCeti.isCompact_setOf_lipschitzWith_apply_mem_of_isCompact_cthickening` its interval form.
* `TauCeti.isCompact_setOfPred_lipschitzWith`: the uniformly Lipschitz maps into a compact space
  form a compact set, and
  `TauCeti.isCompact_setOfPred_lipschitzWith_antilipschitzWithFrom` adds an anchor with a
  fixed antilipschitz constant, and
  `TauCeti.isCompact_setOfPred_lipschitzWith_antilipschitzWithFrom_le_infEDist` a lower bound on
  the distance from the image of the anchor to a fixed set.
* `TauCeti.isCompact_setOf_lipschitzWith_apply_eq`: for a proper target, uniformly Lipschitz
  maps with a common value at a fixed point form a compact set, with
  `TauCeti.isCompact_setOf_lipschitzWith_apply_eq_of_isCompact_closedBall` its interval form for
  a compact closed ball.

## References

* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall 2000, §47 (Ascoli's theorem).
-/

public section

open Filter Set Topology Uniformity

variable {X Y : Type*} [TopologicalSpace X]

namespace ContinuousMap

end ContinuousMap

namespace ArzelaAscoli

/-- **The Arzelà–Ascoli theorem in `C(X, Y)`.** An equicontinuous family of continuous maps
whose values at each point lie in a common compact set has relatively compact range in the
compact-open topology. No assumption on the topology of `X` is needed. -/
theorem isCompact_closure_range_of_equicontinuous [UniformSpace Y]
    {ι : Type*} {f : ι → C(X, Y)} (hf : Equicontinuous fun i ↦ ⇑(f i))
    (hfpt : ∀ x, ∃ Q, IsCompact Q ∧ ∀ i, f i x ∈ Q) : IsCompact (closure (range f)) := by
  choose Q hQ hfQ using hfpt
  -- The pointwise closure `P` of the family is equicontinuous, and compact by Tychonoff.
  set P : Set (X → Y) := closure (range fun i ↦ ⇑(f i))
  have hPeq : P.Equicontinuous := by
    refine Set.Equicontinuous.closure ?_
    rw [Set.Equicontinuous, ← comp_rangeSplitting (fun i ↦ ⇑(f i))]
    exact hf.comp (rangeSplitting _)
  have hP : IsCompact P :=
    (isCompact_univ_pi fun x ↦ (hQ x).closure).of_isClosed_subset isClosed_closure
      (closure_minimal (range_subset_iff.2 fun i x _ ↦ subset_closure (hfQ x i))
        (isClosed_set_pi fun x _ ↦ isClosed_closure))
  -- The continuous maps whose underlying functions lie in `P` form a compact set, since
  -- pointwise and compact convergence agree on equicontinuous sets. It is closed and contains
  -- the family, hence contains its closure.
  set S : Set C(X, Y) := {g | ⇑g ∈ P}
  have hS : IsCompact S := by
    have himage : ContinuousMap.toFun '' S = P :=
      Subset.antisymm (image_subset_iff.2 fun _ hg ↦ hg)
        fun p hp ↦ ⟨⟨p, hPeq.continuous_of_mem hp⟩, hp, rfl⟩
    exact ArzelaAscoli.isCompact_of_equicontinuous S (himage ▸ hP)
      (hPeq.comp fun g : S ↦ (⟨⇑(g : C(X, Y)), g.property⟩ : P))
  exact hS.of_isClosed_subset isClosed_closure (closure_minimal
    (range_subset_iff.2 fun i ↦ subset_closure (mem_range_self i))
    (isClosed_closure.preimage (continuous_pi continuous_eval_const)))

end ArzelaAscoli

namespace ArzelaAscoli

end ArzelaAscoli

/- The anchored compactness argument below is adapted from the path-tightness development in
the public formalizations https://github.com/frenzymath/PoincareConjecture and
https://github.com/frenzymath/lean-eval-submissions. -/

namespace TauCeti

open Function
open scoped NNReal UniformConvergence

section Lipschitz

open ContinuousMap
open scoped ENNReal NNReal unitInterval

variable {Y : Type*} [MetricSpace Y]

end Lipschitz

end TauCeti
