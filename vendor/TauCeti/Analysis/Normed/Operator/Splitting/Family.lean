/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Operator/Splitting/Family.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Normed.Operator.Splitting.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordinates for families of split kernels

If `A x` paired with a fixed coordinate `q` is invertible, then `q` identifies
`ker (A x)` with a fixed space `G`. These identifications are continuous on the
actual kernel locus in `X × E`, not just fibrewise. The inverse parametrization
is `ContinuousLinearMap.kerSection`; it has the regularity of the operator family.

This gives local product charts for kernels of surjective operator families. Between
finite-dimensional spaces, projections onto the range and the kernel of `A x₀` always give such
coordinates near `x₀` (`ContinuousLinearMap.exists_isOpen_isInvertible_prod_comp`), with an
inverse depending continuously on `x` for a continuous family
(`ContinuousLinearMap.exists_isOpen_continuousOn_inverse_prod_comp`).
For stabilized Fredholm operators the model `G` is finite dimensional, so these
charts are the local input for the determinant bundle construction. For a stabilizer `V` of the
target, the normalized right inverse of `A x + inclusion_V` likewise has the regularity of the
family (`ContinuousLinearMap.contDiffAt_kerSection_coprod`), and so does its `V`-component
(`ContinuousLinearMap.contDiffAt_snd_comp_kerSection_coprod`); where `V` is complementary to the
range, that component is the projection onto `V` along the range.

The construction uses Mathlib's smooth inversion of bounded operators and the
fixed-operator kernel section from `Splitting.Basic`.
-/

public section

open Set Topology
open scoped ContDiff

namespace ContinuousLinearMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

section Stabilizer

variable {V : Submodule 𝕜 F} [CompleteSpace V] {q : (E × V) →L[𝕜] G}

end Stabilizer

variable {X : Type*} [TopologicalSpace X] {A : X → E →L[𝕜] F} {q : E →L[𝕜] G}

/-- An invertible pair remains invertible on an open neighbourhood for a family continuous
at the base point. The same complementary coordinate gives kernel coordinates throughout
that neighbourhood. -/
theorem exists_isOpen_isInvertible_prod {x₀ : X} (hA : ContinuousAt A x₀)
    (h : ((A x₀).prod q).IsInvertible) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, ((A x).prod q).IsInvertible := by
  have hp : ContinuousAt (fun x ↦ (A x).prod q) x₀ :=
    (prodL (𝕜 := 𝕜) (E := E) (F := F) (G := G) 𝕜).continuousAt.comp
      (hA.prodMk continuousAt_const)
  obtain ⟨U, hUsub, hU, hx₀⟩ := mem_nhds_iff.mp (hp.eventually h.eventually_nhds)
  exact ⟨U, hU, hx₀, fun _ hx ↦ hUsub hx⟩

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace X] {A : X → E →L[𝕜] F}

/-- Splitting coordinates for a family of operators between finite-dimensional spaces: a
continuous projection `p` onto `range (A x₀)` and a continuous projection `q` onto
`ker (A x₀)` such that the pair `(p ∘ A x, q)` is invertible on an open neighbourhood of `x₀`. -/
theorem exists_isOpen_isInvertible_prod_comp {x₀ : X} (hA : ContinuousAt A x₀) :
    ∃ p : F →L[𝕜] (A x₀).range, (∀ y : (A x₀).range, p y = y) ∧
      ∃ q : E →L[𝕜] (A x₀).ker, (∀ v : (A x₀).ker, q v = v) ∧
        ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, ((p ∘L A x).prod q).IsInvertible := by
  have := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient
    (Submodule.isClosed_of_finiteDimensional (A x₀).range)
  obtain ⟨q, hq⟩ := (A x₀).ker_closedComplemented_of_finiteDimensional_range
  -- At `x₀` the pair is injective between spaces of equal dimension, hence invertible.
  have hinj := prod_comp_injective hp hq
  have hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 ((A x₀).range × (A x₀).ker) := by
    rw [Module.finrank_prod, LinearMap.finrank_range_add_finrank_ker]
  let e : E ≃L[𝕜] (A x₀).range × (A x₀).ker :=
    (LinearEquiv.ofBijective ((p ∘L A x₀).prod q : E →ₗ[𝕜] _)
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
      ).toContinuousLinearEquiv
  have he : (e : E →L[𝕜] (A x₀).range × (A x₀).ker) = (p ∘L A x₀).prod q :=
    ContinuousLinearMap.ext fun v ↦ by
      simp [e, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.ofBijective_apply]
  exact ⟨p, hp, q, hq, exists_isOpen_isInvertible_prod (continuousAt_const.clm_comp hA) ⟨e, he⟩⟩

/-- Splitting coordinates for a continuous family of operators between finite-dimensional
spaces, with a continuous inverse: a continuous projection `p` onto `range (A x₀)` and a
continuous projection `q` onto `ker (A x₀)` such that, on an open neighbourhood `U ⊆ s` of `x₀`,
the pair `(p ∘ A x, q)` is invertible and its inverse depends continuously on `x`. -/
theorem exists_isOpen_continuousOn_inverse_prod_comp {s : Set X} {x₀ : X}
    (hA : ContinuousOn A s) (hs : IsOpen s) (hx₀ : x₀ ∈ s) :
    ∃ p : F →L[𝕜] (A x₀).range, (∀ y : (A x₀).range, p y = y) ∧
      ∃ q : E →L[𝕜] (A x₀).ker, (∀ v : (A x₀).ker, q v = v) ∧
        ∃ U ⊆ s, IsOpen U ∧ x₀ ∈ U ∧ (∀ x ∈ U, ((p ∘L A x).prod q).IsInvertible) ∧
          ContinuousOn (fun x ↦ ((p ∘L A x).prod q).inverse) U := by
  have := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨p, hp, q, hq, V, hV, hx₀V, hinv⟩ :=
    exists_isOpen_isInvertible_prod_comp (hA.continuousAt (hs.mem_nhds hx₀))
  have hT : ContinuousOn (fun x ↦ (p ∘L A x).prod q) s :=
    (prodL 𝕜).continuous.comp_continuousOn
      ((continuousOn_const.clm_comp hA).prodMk continuousOn_const)
  refine ⟨p, hp, q, hq, s ∩ V, inter_subset_left, hs.inter hV, ⟨hx₀, hx₀V⟩,
    fun x hx ↦ hinv x hx.2, fun x hx ↦ ?_⟩
  exact ((hinv x hx.2).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt
    (f := fun x ↦ (p ∘L A x).prod q) ((hT x hx.1).mono inter_subset_left)

end ContinuousLinearMap
