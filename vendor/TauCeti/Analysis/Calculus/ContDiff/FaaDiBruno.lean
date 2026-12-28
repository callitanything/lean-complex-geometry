/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/ContDiff/FaaDiBruno.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.MetricSpace.Holder

/-!
# Continuity, smoothness, and algebra of the Faà di Bruno composition

The `m`-th coefficient of `q.taylorComp p` is a finite sum, over the ordered partitions of `m`,
of continuous multilinear expressions in the coefficients of `q` and `p` of order at most `m`.
It depends only on `q 0, …, q m` and `p 1, …, p m` (`FormalMultilinearSeries.taylorComp_congr`),
depends continuously and smoothly on those finitely many coefficients (`Filter.Tendsto.taylorComp`,
`ContDiffWithinAt.taylorComp`, `ContDiffOn.taylorComp`, `ContDiffAt.taylorComp`), distributes over
sums and products (`FormalMultilinearSeries.add_taylorComp`,
`FormalMultilinearSeries.prod_taylorComp`), admits `FormalMultilinearSeries.id` as a two-sided unit
(`FormalMultilinearSeries.taylorComp_id`, `FormalMultilinearSeries.id_taylorComp`), postcomposes
along the formal Taylor series of continuous linear maps
(`ContinuousLinearMap.ftaylorSeries_taylorComp`), preserves slot symmetry
(`FormalMultilinearSeries.taylorComp_comp_perm`), and is associative across arbitrary formal
multilinear series (`FormalMultilinearSeries.taylorComp_assoc`).

For `0 < m`, the single-block partition `OrderedFinpartition.single m` is the unique ordered
partition of length `1`, and every other partition has strictly smaller parts
(`OrderedFinpartition.partSize_lt_of_ne_single`) and length at least `2`
(`OrderedFinpartition.one_lt_length_of_ne_single`). Consequently, an outer series vanishing in
orders `2` through `m` reduces `q.taylorComp p m` to its linear term
(`FormalMultilinearSeries.taylorComp_of_eq_zero`), and when two inner series agree in orders `1`
through `m - 1`, all nonlinear partition terms cancel in the `m`-th composite coefficient
(`FormalMultilinearSeries.taylorComp_sub_taylorComp_of_eq_lt_right`). Dually, using the singleton
partition `OrderedFinpartition.atomic m` (`OrderedFinpartition.length_lt_of_ne_atomic`), when two
outer series agree in orders `1` through `m - 1`, their composite difference reduces to the atomic
term (`FormalMultilinearSeries.taylorComp_sub_taylorComp_of_eq_lt_left`). An ordered partition is
uniquely determined by its unordered family of block ranges
(`OrderedFinpartition.eq_of_forall_exists_range_emb_eq`), so permutations of `Fin n` act on
`OrderedFinpartition n` via pushforward (`OrderedFinpartition.mapPerm`,
`OrderedFinpartition.permEquiv`).

The inductive step in `FormalMultilinearSeries.taylorComp_assoc` splits ordered partitions of
`m + 1` via `OrderedFinpartition.extendEquiv` and differentiates along lines in formal series
space; the partition-extension term matching in `curryLeftSeries_taylorComp` is adapted from
`faaDiBruno_aux1`, `faaDiBruno_aux2`, and `HasFTaylorSeriesUpToOn.comp` in
`Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno` (Sébastien Gouëzel).

The same expansion bounds the norm of the `m`-th coefficient
(`FormalMultilinearSeries.norm_taylorComp_le`): if the coefficients of `p` of orders `1` through
`m` have norm at most `B`, it is at most `max 1 B ^ m` times the sum, over the ordered partitions
`c` of `m`, of `‖q c.length‖`. For a composite `g ∘ f` this bounds the `m`-th derivative by the
derivatives of `g` of order at most `m` (`ContDiffAt.norm_iteratedFDeriv_comp_le_sum`), keeping
track of each order separately, as needed for changes of variables in Sobolev spaces. In
particular, a `Cᵐ` function on a proper space composed with a `Cᵐ` map that is bounded together
with its derivatives of order at most `m` has a bounded `m`-th derivative
(`ContDiff.exists_norm_iteratedFDeriv_comp_le`).

Both bounds hold with derivatives measured in units of a length scale `h ≥ 0`: if
`h ^ (k - 1) * ‖p k‖ ≤ B` for `1 ≤ k ≤ m`, then `h ^ m * ‖q.taylorComp p m‖` is at most
`max 1 B ^ m` times the sum of `h ^ c.length * ‖q c.length‖`
(`FormalMultilinearSeries.pow_mul_norm_taylorComp_le`,
`ContDiffAt.pow_mul_norm_iteratedFDeriv_comp_le_sum`), because the parts of an ordered partition
of `m` have sizes adding up to `m`. This is the form needed for changes of charts in semiclassical
Sobolev norms, where a chart at scale `h` has `h ^ (k - 1) * ‖Dᵏ f‖` bounded rather than `‖Dᵏ f‖`.
In particular, if `h ^ k * ‖Dᵏ g‖ ≤ A` for `k ≤ m`, then
`h ^ m * ‖Dᵐ (g ∘ f)‖ ≤ max 1 B ^ m * #{ordered partitions of m} * A`
(`ContDiffAt.pow_mul_norm_iteratedFDeriv_comp_le`).
-/

public section

open Filter Topology
open scoped ContDiff

namespace OrderedFinpartition

end OrderedFinpartition

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The `m`-th coefficient of the Taylor composition `q.taylorComp p` is continuous in the
coefficients of `q` of order at most `m` and of `p` of orders `1` through `m` (the constant
coefficient of `p` does not enter). -/
theorem Filter.Tendsto.taylorComp {α : Type*} {l : Filter α}
    {q : α → FormalMultilinearSeries 𝕜 F G} {p : α → FormalMultilinearSeries 𝕜 E F}
    {q₀ : FormalMultilinearSeries 𝕜 F G} {p₀ : FormalMultilinearSeries 𝕜 E F} {m : ℕ}
    (hq : ∀ k ≤ m, Tendsto (fun a ↦ q a k) l (𝓝 (q₀ k)))
    (hp : ∀ k, 1 ≤ k → k ≤ m → Tendsto (fun a ↦ p a k) l (𝓝 (p₀ k))) :
    Tendsto (fun a ↦ (q a).taylorComp (p a) m) l (𝓝 (q₀.taylorComp p₀ m)) := by
  refine tendsto_finsetSum _ fun c _ ↦ ?_
  have hB := ((c.compAlongOrderedFinpartitionL 𝕜 E F G).continuous.tendsto _).comp
    (hq c.length c.length_le)
  have hP : Tendsto (fun a i ↦ p a (c.partSize i)) l (𝓝 fun i ↦ p₀ (c.partSize i)) :=
    tendsto_pi_nhds.2 fun i ↦ hp _ (c.partSize_pos i) (c.partSize_le i)
  exact (continuous_eval.tendsto _).comp (hB.prodMk_nhds hP)

namespace FormalMultilinearSeries

end FormalMultilinearSeries
