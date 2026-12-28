/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/LocalHomology/TopHomology.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Section
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# The top homology of a compact manifold

Let `M` be a Hausdorff space modelled on a real normed space `E` of finite dimension `n`, that is,
a topological `n`-manifold without boundary. Restricting a class of `Hₖ(M, M ∖ M)` to the
points of `M` gives a cone `TauCeti.localHomologySystemCone` over the local homology system
`x ↦ Hₖ(M, M ∖ {x})`: the restrictions of a global class are compatible with the transport of
local homology along paths
(`TauCeti.localHomologyRestriction_univ_comp_localHomologyTransport`). The cone point
`Hₖ(M, M ∖ M) = Hₖ(M, ∅)` is identified with `Hₖ(M)` by the ordinary-to-relative quotient map.

For `M` compact, with coefficients in a module, this cone is a limit cone in degree `n`
(`TauCeti.isLimitLocalHomologySystemCone`): the top homology `Hₙ(M)` is the module of
transport-invariant families of local homology classes, the global sections of the local homology
system. This is Hatcher's description of `Hₙ(M; R)` by sections of the covering space `M_R`.

If `M` is moreover connected, a transport-invariant family is determined by its value at one point
`x`. So the restriction `Hₙ(M) ⟶ Hₙ(M, M ∖ {x})` is injective
(`TauCeti.localHomologySystemCone_π_app_injective`). Its image consists of the local classes fixed
by the transport along every loop at `x`
(`TauCeti.mem_range_localHomologySystemCone_π_app_iff`), with no connectedness needed. In
particular, for a compact simply connected manifold the restriction is an isomorphism
(`TauCeti.isIso_localHomologySystemCone_π_app`), so that `Hₙ(M; N) ≅ N` for `n > 0`
(`TauCeti.singularHomologyIsoOfSimplyConnectedSpace`). With coefficients `N` free of rank one over
a domain, the restriction is an isomorphism as soon as `Hₙ(M; N)` is nonzero
(`TauCeti.singularHomologyToLocalHomology_bijective_of_ne_zero`): transport along a loop acts on the
local homology, a module free of rank one, by an automorphism fixing the nonzero image of a nonzero
class, hence trivially.

No orientability hypothesis is involved: orientability enters only through the action of loops at
`x` on the local homology `Hₙ(M, M ∖ {x})`, which is trivial when `M` is simply connected.

Without connectedness, a compact manifold has finitely many path components, so finitely many
points detect its top homology (`TauCeti.exists_finset_hom_ext_localHomologySystemCone`), and
`Hₙ(M; N)` embeds into a finite direct sum of copies of `N`. Over a ring over which every module
has projective dimension at most one, such as `ℤ`, with `N` projective, the top homology is
therefore projective (`TauCeti.projective_localHomology_univ`), and so is `Hₘ(M; N)` for every
`m ≥ n` (`TauCeti.projective_singularHomology_of_compactSpace`). This is the input the universal
coefficient theorem needs for the vanishing of the cohomology of `M` above its dimension.

## Main results

* `TauCeti.localHomologySystemCone`: the restrictions `Hₖ(M) ⟶ Hₖ(M, M ∖ {x})`, as a cone over
  the local homology system.
* `TauCeti.isLimitLocalHomologySystemCone`: for compact `M`, the cone is a limit in degree `n`.
* `TauCeti.localHomology_univ_ext_of_localHomologySystemCone`: for compact `M`, classes of
  `Hₙ(M, M ∖ M)` with the same restrictions to the points of a set meeting every path component
  are equal.
* `TauCeti.localHomologySystemCone_π_app_injective` and
  `TauCeti.mem_range_localHomologySystemCone_π_app_iff`: for compact `M`, restriction to a point
  has image the classes invariant under transport along loops in degree `n`, and it is injective
  if `M` is connected.
* `TauCeti.singularHomologyToLocalHomology_injective`: for compact connected `M`, the map
  `Hₙ(M) → Hₙ(M, M ∖ {x})` is injective.
* `TauCeti.singularHomology_ext_of_singularHomologyToLocalHomology`: for compact `M`, classes of
  `Hₙ(M)` with the same images in local homology at the points of a set meeting every path
  component are equal.
* `TauCeti.singularHomologyToLocalHomology_surjective_of_ne_zero` and
  `TauCeti.singularHomologyToLocalHomology_bijective_of_ne_zero`: for compact connected `M`, with
  coefficients free of rank one over a domain, the map `Hₙ(M; N) → Hₙ(M, M ∖ {x}; N)` is surjective,
  hence bijective, as soon as `Hₙ(M; N)` is nonzero.
* `TauCeti.isIso_localHomologySystemCone_π_app` and
  `TauCeti.singularHomologyIsoOfSimplyConnectedSpace`: for compact simply connected `M`,
  `Hₙ(M) ≅ Hₙ(M, M ∖ {x}) ≅ N`.
* `TauCeti.exists_finset_hom_ext_localHomologySystemCone`: for compact `M`, restrictions to
  finitely many points detect the top homology.
* `TauCeti.projective_localHomology_univ` and `TauCeti.projective_singularHomology_of_compactSpace`:
  over a hereditary ring, the homology of a compact manifold is projective from the dimension on.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Lemma 3.27 and Theorem 3.26.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set

universe w v u

namespace TauCeti

section Cone

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  (M E : Type w) [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- The restrictions `Hₖ(M, M ∖ M) ⟶ Hₖ(M, M ∖ {x})` to the points of `M`, as a cone over the
local homology system. The cone point `Hₖ(M, M ∖ M) = Hₖ(M, ∅)` is the singular homology of `M`,
through the ordinary-to-relative quotient map. -/
@[expose, simps]
def localHomologySystemCone (k : ℕ) : Cone (localHomologySystem R M E k) where
  pt := localHomology R (univ : Set M) k
  π :=
    { app x := localHomologyRestriction R (subset_univ {x.as}) k
      naturality x y f := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, localHomologySystem_map]
        exact (Category.id_comp _).trans
          (localHomologyRestriction_univ_comp_localHomologyTransport R (E := E) k f).symm }

end Cone

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ)
  (M E : Type w) [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- **The top homology of a compact manifold is the module of parallel families of local
classes.** For a compact Hausdorff space modelled on a real normed space of finite dimension `n`,
the restrictions `Hₙ(M, M ∖ M; N) ⟶ Hₙ(M, M ∖ {x}; N)` exhibit `Hₙ(M, M ∖ M; N)` as the limit of
the local homology system: every transport-invariant family of local classes is the family of
restrictions of exactly one class. -/
def isLimitLocalHomologySystemCone [CompactSpace M] {n : ℕ} (hn : finrank ℝ E = n) :
    IsLimit (localHomologySystemCone N M E n) := by
  refine isLimitOfReflects (forget (ModuleCat.{w} Λ)) ((Types.isLimit_iff _).2 ?_).some
  intro s hs
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_localHomologyRestriction_eq_of_invariant N hn
    isCompact_univ (fun x ↦ s (FundamentalGroupoid.mk x)) fun f ↦ hs f
  exact ⟨γ, fun x ↦ hγ x.as (mem_univ _), fun δ hδ ↦ huniq δ fun x _ ↦ hδ (.mk x)⟩

variable {M E}

/-- **The top homology of a compact manifold is determined on a set meeting every path
component**: two classes of `Hₙ(M, M ∖ M; N)` are equal as soon as their images in the local
homology `Hₙ(M, M ∖ {x}; N)` agree at every point `x` of a set `D` from which every point of `M`
can be reached by a path. -/
theorem localHomology_univ_ext_of_localHomologySystemCone [CompactSpace M] {n : ℕ}
    (hn : finrank ℝ E = n) {D : Set M} (hD : ∀ y, ∃ x ∈ D, Joined x y)
    {γ δ : (localHomology N (univ : Set M) n : ModuleCat.{w} Λ)}
    (h : ∀ x ∈ D, (localHomologySystemCone N M E n).π.app (.mk x) γ =
      (localHomologySystemCone N M E n).π.app (.mk x) δ) :
    γ = δ := by
  refine Concrete.isLimit_ext _ (isLimitLocalHomologySystemCone N M E hn) γ δ fun y ↦ ?_
  obtain ⟨x, hx, hxy⟩ := hD y.as
  -- Transport the equality at `x` along a path from `x` to `y`.
  let f : FundamentalGroupoid.mk x ⟶ y := Path.Homotopic.Quotient.mk hxy.somePath
  rw [← Cone.w _ f]
  exact congrArg (ConcreteCategory.hom ((localHomologySystem N M E n).map f)) (h x hx)

/-- **A top-dimensional class of a compact manifold is determined on a set meeting every path
component**: two classes of `Hₙ(M; N)` are equal as soon as their images in the local homology
`Hₙ(M, M ∖ {x}; N)` agree at every point `x` of a set `D` from which every point of `M` can be
reached by a path. A dense set `D` qualifies, since path components of a manifold are open. -/
theorem singularHomology_ext_of_singularHomologyToLocalHomology [CompactSpace M] {n : ℕ}
    (hn : finrank ℝ E = n) {D : Set M} (hD : ∀ y, ∃ x ∈ D, Joined x y)
    {μ μ' : ((TopCat.toSSet.obj (TopCat.of M)).homology N n : ModuleCat.{w} Λ)}
    (h : ∀ x ∈ D,
      singularHomologyToLocalHomology N x n μ = singularHomologyToLocalHomology N x n μ') :
    μ = μ' := by
  refine (singularHomologyπ_compl_univ_bijective M N n).1
    (localHomology_univ_ext_of_localHomologySystemCone N hn hD fun x hx ↦ ?_)
  have hx' := h x hx
  rwa [singularHomologyToLocalHomology_apply, singularHomologyToLocalHomology_apply,
    ← localHomologySystemCone_π_app N M E n (FundamentalGroupoid.mk x)] at hx'

/-- **A top-dimensional class of a compact connected manifold is determined at one point**: the map
`Hₙ(M; N) → Hₙ(M, M ∖ {x}; N)` to the local homology at any point `x` is injective. -/
theorem singularHomologyToLocalHomology_injective [CompactSpace M] [ConnectedSpace M] {n : ℕ}
    (hn : finrank ℝ E = n) (x : M) :
    Function.Injective (singularHomologyToLocalHomology N x n) := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := M)
  intro γ δ h
  exact singularHomology_ext_of_singularHomologyToLocalHomology N hn (D := {x})
    (fun y ↦ ⟨x, rfl, PathConnectedSpace.joined x y⟩) (by rintro _ rfl; exact h)

end TauCeti
