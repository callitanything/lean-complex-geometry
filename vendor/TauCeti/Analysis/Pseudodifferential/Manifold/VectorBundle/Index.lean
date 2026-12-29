/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Manifold/VectorBundle/Index.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Fredholm.ContinuousFamily
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
import TauCeti.Analysis.Complex.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.Pseudodifferential.Adjoint.Basic
public import TauCeti.Analysis.Pseudodifferential.LocalSymbol.Elliptic
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod
public import TauCeti.Geometry.Manifold.VectorField.Constant

/-!
# The index of an elliptic operator between vector bundles

Let `M` be a compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles over
`M` with finite-dimensional model fibres, and read the Sobolev spaces `H^s(M; E)` and `H^s(M; F)`
through chart and frame data whose chart cutoffs add up to `1` (`TauCeti.sectionChartSobolevSpace`).
An elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` extends to a
Fredholm operator `P_s : H^s(M; E) → H^{s - m}(M; F)`
(`TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension`), so it has an
integer index `dim ker P_s - dim coker P_s` (`ContinuousLinearMap.index`), which does not depend on
`s` (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq`). This file proves
the elementary rules for this index of Atiyah and Singer, §6, for operators between bundles. They
are the bundle forms of the rules in `TauCeti.Analysis.Pseudodifferential.Manifold.Index`.

* **The index ignores lower order terms.** Adding an operator `R : Γ(E) → Γ(F)` of any order
  `m' < m` keeps `P + R` Fredholm with the same index
  (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_add_of_mem`): the
  extension of `R` to `H^s(M; E) → H^{s - m}(M; F)` gains `m - m' > 0` orders, so it is compact by
  Rellich's theorem (`TauCeti.isCompactOperator_sectionChartSobolevExtension_of_mem`), and compact
  perturbations keep the index (`ContinuousLinearMap.index_add_of_isCompactOperator`). In
  particular the index depends only on the principal symbol `σ_m(P)(x, ξ) : E_x → F_x`
  (`index_sectionChartSobolevExtension_eq_of_sectionClassicalPrincipalSymbol_eq` in
  `TauCeti.IsSectionClassicalElliptic`). On smooth sections, where the index involves no chart and
  frame data, `P + R` and `P` have the same index for `R` of order `m - 1`
  (`TauCeti.IsSectionClassicalElliptic.index_add_of_mem_sub_one`).
* **The index is additive under composition.** For elliptic `P : Γ(E) → Γ(F)` of order `m` and
  `S : Γ(F) → Γ(G)` of order `m'`, the extension of `S ∘ P` is the composition of those of `S` and
  `P` (`TauCeti.sectionChartSobolevExtension_comp_of_mem`), so its index is the sum of their
  indices (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp`).
  Composing with an operator whose extension is bijective keeps the index
  (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp_of_bijective`).
* **Operators with a positive scalar principal symbol have index zero.** If the principal symbol
  of `Λ : Γ(E) → Γ(E)` is `a(x, ξ) • 1` for a scalar function `a` with values in the slit plane
  `ℂ \ (-∞, 0]` at nonzero covectors, for instance a positive one, the index of `Λ` is `0`
  (`index_sectionChartSobolevExtension_eq_zero_of_sectionClassicalPrincipalSymbol_eq_smul_id`).
  The square root of `a`, taken in the slit plane, times the identity, is a smooth homogeneous
  symbol (`TauCeti.smul_id_mem_sectionHomogeneousCotangentSymbols`) and so the principal symbol of
  an operator `R` of order `m / 2` of the same kind. Then `R ∘ R` and `Λ` have the same principal
  symbol, so the index of `Λ` is twice that of `R`; repeating, it is divisible by every power of
  `2`, hence `0`.
* **Changing the order keeps the index** (Atiyah and Singer, (6.3)). Composing an elliptic `P` on
  the right with such an operator `Λ` keeps the index
  (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp_of_eq_smul_id`).
  On a compact manifold there are such operators of every real order, so every elliptic operator
  between `E` and `F` has the index of an elliptic operator between `E` and `F` of any prescribed
  order (`TauCeti.IsSectionClassicalElliptic.exists_index_sectionChartSobolevExtension_eq`).
* **A parametrix has the opposite index.** If `Q : Γ(F) → Γ(E)` of order `-m` inverts `P` on both
  sides modulo operators of negative order, then both composites of the extensions are compact
  perturbations of the identity, and `index Q = -index P`
  (`TauCeti.index_sectionChartSobolevExtension_eq_neg_of_comp_sub_id_mem_of_neg`).
* **The index is locally constant in elliptic families.** Along a family `x ↦ ∑ₖ fₖ(x) Aₖ` of
  elliptic operators `Γ(E) → Γ(F)` of order `m` with continuous coefficients `fₖ`, the extensions
  depend continuously on `x` in operator norm, so the index is locally constant
  (`TauCeti.isLocallyConstant_index_sectionChartSobolevExtension_sum_smul`). In particular two
  operators whose principal symbols are joined by the straight-line homotopy
  `(1 - τ) σ_m(P) + τ σ_m(R)` of symbols bijective off the zero section have the same index
  (`TauCeti.index_sectionChartSobolevExtension_eq_of_segment`), which is (6.2) of Atiyah and Singer
  for straight-line homotopies.
* **The index is invariant under homotopies of elliptic symbols.** Let `y ↦ a_y` be a family of
  smooth positively homogeneous `Hom(E, F)`-valued symbols of degree `m`, bijective at every
  nonzero covector, whose readings in all trivializations and charts depend continuously on `y`
  as homogeneous symbols. For any operators `P_y : Γ(E) → Γ(F)` of order `m` with principal
  symbols `a_y`, the index of `P_y` is a locally constant function of `y`
  (`isLocallyConstant_index_sectionChartSobolevExtension_of_sectionClassicalPrincipalSymbol_eq` in
  `TauCeti`); no continuity of `y ↦ P_y` is assumed. Indeed the continuous linear quantization `Q`
  of principal symbols between bundles
  (`TauCeti.exists_linearMap_sectionClassicalPrincipalSymbol_eq_and_continuous`) gives a family
  `Q(a_y)` with the same principal symbols, hence the same indices, and with extensions continuous
  in `y` in operator norm. So two operators whose principal symbols are joined by such a family
  over a preconnected space, for instance over `[0, 1]`, have the same index
  (`TauCeti.index_sectionChartSobolevExtension_eq_of_homotopy`), which is (6.2) of Atiyah and
  Singer. A family whose readings are jointly smooth in the parameter, the position and the
  nonzero frequency is such a family
  (`Bundle.Trivialization.continuous_chartHomogeneousSymbol_of_contDiffOn`),
  so the index is invariant along jointly smooth homotopies of elliptic symbols
  (`TauCeti.index_sectionChartSobolevExtension_eq_of_contDiffOn_homotopy`).
* **The index is additive under direct sums.** The index of an elliptic operator is its index
  `dim ker P - dim (Γ(F) ⧸ P Γ(E))` on smooth sections
  (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_index`), and on smooth
  sections the direct sum `[[P, 0], [0, P₂]] : Γ(E ×ᵇ E₂) → Γ(F ×ᵇ F₂)` of elliptic operators of
  the same order is the product map `P × P₂`
  (`ContMDiffSection.blockLinearMap_zero₁₂_zero₂₁_eq_prodMap`), whose kernel and cokernel are the
  products of those of `P` and `P₂` (`ContMDiffSection.index_blockLinearMap_zero₁₂_zero₂₁`). So the
  index of the direct sum is the sum of the indices
  (`index_sectionChartSobolevExtension_blockLinearMap_zero₁₂_zero₂₁` in
  `TauCeti.IsSectionClassicalElliptic`), for any chart and frame data of the six bundles. Adding a
  summand `P₂` that is bijective on smooth sections keeps the index
  (`index_sectionChartSobolevExtension_blockLinearMap_zero₁₂_zero₂₁_of_bijective` in
  `TauCeti.IsSectionClassicalElliptic`).

## Main results

* `TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension_add_of_mem`,
  `TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_add_of_mem`:
  perturbations of lower order keep the Fredholm property and the index.
* `TauCeti.IsSectionClassicalElliptic.index_add_of_mem_sub_one`: on smooth sections, perturbations
  of order one lower keep the index.
* `index_sectionChartSobolevExtension_eq_of_sectionClassicalPrincipalSymbol_eq` in
  `TauCeti.IsSectionClassicalElliptic`: elliptic operators with the same principal symbol have the
  same index.
* `TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp`: the index of a
  composition is the sum of the indices.
* `TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp_of_bijective`:
  composing with an operator with bijective extension keeps the index.
* `index_sectionChartSobolevExtension_eq_zero_of_sectionClassicalPrincipalSymbol_eq_smul_id`:
  an operator whose principal symbol is a scalar in the slit plane times the identity has index
  `0`.
* `TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp_of_eq_smul_id`:
  composing with such an operator keeps the index.
* `TauCeti.IsSectionClassicalElliptic.exists_index_sectionChartSobolevExtension_eq`: the index of
  an elliptic operator is the index of an elliptic operator of any prescribed real order.
* `TauCeti.index_sectionChartSobolevExtension_eq_neg_of_comp_sub_id_mem_of_neg`: a two-sided
  parametrix has the opposite index.
* `TauCeti.isLocallyConstant_index_sectionChartSobolevExtension_sum_smul`,
  `TauCeti.index_sectionChartSobolevExtension_eq_of_segment`: the index is locally constant along
  continuous finite-dimensional families of elliptic operators, in particular along a
  straight-line homotopy of elliptic principal symbols.
* `isLocallyConstant_index_sectionChartSobolevExtension_of_sectionClassicalPrincipalSymbol_eq` in
  `TauCeti`, `TauCeti.index_sectionChartSobolevExtension_eq_of_homotopy`: the index is locally
  constant along continuous families of elliptic principal symbols, so it is invariant under their
  homotopies.
* `TauCeti.index_sectionChartSobolevExtension_eq_of_contDiffOn_homotopy`: the index is invariant
  under jointly smooth homotopies of elliptic principal symbols.
* `index_sectionChartSobolevExtension_blockLinearMap_zero₁₂_zero₂₁` in
  `TauCeti.IsSectionClassicalElliptic`: the index of a direct sum is the sum of the indices.
* `index_sectionChartSobolevExtension_blockLinearMap_zero₁₂_zero₂₁_of_bijective` in
  `TauCeti.IsSectionClassicalElliptic`: stabilization by an operator bijective on smooth sections
  keeps the index.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the index depends only on the symbol, (6.2) its homotopy invariance,
  and (6.3) its invariance under change of order).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §19.2.
-/

public section

noncomputable section

open Bundle TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m m' : ℝ}
  {κ ι ν μ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W}

/-! ### Perturbations of lower order -/

section Perturbation

variable (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
  (hPe : IsSectionClassicalElliptic m P)
  (hR : R ∈ sectionClassicalPseudodifferentialOperators m') (hm : m' < m)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ)

include hP hPe hR hm hψ hρψ hφ hχφ

/-- **Perturbations of lower order keep the index.** On a compact manifold, if `P : Γ(E) → Γ(F)` is
an elliptic classical pseudodifferential operator of order `m` and `R : Γ(E) → Γ(F)` a classical
pseudodifferential operator of order `m' < m`, then the extensions of `P + R` and of `P` to
`H^s(M; E) → H^{s - m}(M; F)` have the same index. -/
theorem IsSectionClassicalElliptic.index_sectionChartSobolevExtension_add_of_mem :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P + R) s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  rw [sectionChartSobolevExtension_add_of_mem hP hR hψ hρψ le_rfl (by linarith)]
  exact ContinuousLinearMap.index_add_of_isCompactOperator
    (hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s)
    (isCompactOperator_sectionChartSobolevExtension_of_mem hR hψ hρψ (by linarith))

end Perturbation

namespace IsSectionClassicalElliptic

/-- **The index depends only on the principal symbol.** On a compact manifold, if
`P : Γ(E) → Γ(F)` is an elliptic classical pseudodifferential operator of order `m` and
`R : Γ(E) → Γ(F)` a classical pseudodifferential operator of order `m` with the same principal
symbol, then the extensions of `R` and `P` to `H^s(M; E) → H^{s - m}(M; F)` have the same index:
`R - P` has order `m - 1`. -/
theorem index_sectionChartSobolevExtension_eq_of_sectionClassicalPrincipalSymbol_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (h : ∀ x ξ,
      sectionClassicalPrincipalSymbol m R x ξ = sectionClassicalPrincipalSymbol m P x ξ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s (s - m)).index =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  simpa using hPe.index_sectionChartSobolevExtension_add_of_mem hP
    (sub_mem_sectionClassicalPseudodifferentialOperators_of_sectionClassicalPrincipalSymbol_eq hR hP
      h) (sub_one_lt m) hψ hρψ hφ hχφ s

end IsSectionClassicalElliptic

/-! ### Compositions -/

section Composition

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle X G]
  [VectorBundle ℝ X G] [VectorBundle ℂ X G] [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)]
  {ν'' μ'' : Type*} [Fintype ν''] [Fintype μ'']
  {e'' : ν'' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he'' : ∀ l, e'' l ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ϑ : ∀ l, 𝓓(⟨(e'' l).target, (e'' l).open_target⟩, ℝ)} {t'' : ν'' → Trivialization X (π X G)}
  [∀ l, MemTrivializationAtlas (t'' l)] {σ : ν'' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hσ : ∀ l, tsupport (σ l) ⊆ (t'' l).baseSet} {b'' : Module.Basis μ'' ℂ X}
  {S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}

/-- **The index is additive under composition.** On a compact manifold, let `P : Γ(E) → Γ(F)` and
`S : Γ(F) → Γ(G)` be elliptic classical pseudodifferential operators of orders `m` and `m'`. The
extension of `S ∘ P` to `H^s(M; E) → H^{s - m - m'}(M; G)` has index the sum of the indices of the
extensions of `S` to `H^{s - m}(M; F) → H^{s - m - m'}(M; G)` and of `P` to
`H^s(M; E) → H^{s - m}(M; F)`. -/
theorem IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp
    (hS : S ∈ sectionClassicalPseudodifferentialOperators m')
    (hSe : IsSectionClassicalElliptic m' S)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hϑ : ∀ x, ∑ l, (e'' l).cutoffPullback (he'' l) (ϑ l) 1 x = 1)
    (hσϑ : ∀ l, ∀ y ∈ tsupport (ϑ l), σ l ((e'' l).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he'' ϑ t'' σ hσ b'' (S ∘ₗ P) s
        (s - m - m')).index =
      (sectionChartSobolevExtension he' φ t' χ hχ b' he'' ϑ t'' σ hσ b'' S (s - m)
          (s - m - m')).index +
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  rw [← sectionChartSobolevExtension_comp_of_mem (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') (t'' := t'') (hσ := hσ) (b'' := b'') hP hS hψ hρψ hφ hχφ le_rfl
    le_rfl]
  exact ContinuousLinearMap.index_comp
    (hSe.isFredholm_sectionChartSobolevExtension hS hφ hχφ hϑ hσϑ (s - m))
    (hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s)

end Composition

/-! ### Parametrices -/

/-! ### Families of elliptic operators -/

/-! ### Scalar principal symbols and changes of order -/

section ScalarSymbol

variable {a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
  {Λ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

/-- The index of the extension `H^s(M; E) → H^{s - m}(M; E)` of an operator `Λ : Γ(E) → Γ(E)` of
order `m` whose principal symbol is `a(x, ξ) • 1`, for a smooth homogeneous function `a` with values
in the slit plane at nonzero covectors, is divisible by every power of `2`. The square root of `a`,
taken in the slit plane, times the identity, is the principal symbol of an operator `R` of order
`m / 2` of the same kind. Then `R ∘ R` has the principal symbol of `Λ`, so the index of `Λ` is
twice that of `R`. -/
private theorem two_pow_dvd_index_sectionChartSobolevExtension_of_eq_smul_id
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (k : ℕ)
    (hΛ : Λ ∈ sectionClassicalPseudodifferentialOperators m)
    (ha : a ∈ homogeneousCotangentSymbols n M m)
    (hslit : ∀ x ξ, ξ ≠ 0 → a x ξ ∈ Complex.slitPlane)
    (hΛσ : ∀ x ξ, sectionClassicalPrincipalSymbol m Λ x ξ = a x ξ • LinearMap.id) (s : ℝ) :
    (2 : ℤ) ^ k ∣
      (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b Λ s (s - m)).index := by
  induction k generalizing m a Λ with
  | zero => simp
  | succ k ih =>
    -- The square root `a'` of `a`, times the identity, is the principal symbol of some `R`.
    set a' := fun x ξ ↦ a x ξ ^ (((2⁻¹ : ℝ)) : ℂ)
    have ha' : a' ∈ homogeneousCotangentSymbols n M (m * 2⁻¹) :=
      cpow_mem_homogeneousCotangentSymbols ha hslit (by norm_num)
    have hslit' (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
        a' x ξ ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 <| Or.inl <| by
        simpa [a'] using (Complex.cpow_one_half_re_pos_iff _).2 (hslit x ξ hξ)
    obtain ⟨R, hR, hRσ⟩ :=
      exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq
        (smul_id_mem_sectionHomogeneousCotangentSymbols (V := V) (E := E) ha') isCompact_univ
        fun x hx ↦ (hx (Set.mem_univ x)).elim
    have hRσ' (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
        sectionClassicalPrincipalSymbol (m * 2⁻¹) R x ξ = a' x ξ • LinearMap.id := by
      rw [hRσ]
    have hRe := isSectionClassicalElliptic_of_sectionClassicalPrincipalSymbol_eq_smul_id hRσ'
      fun x ξ hξ ↦ Complex.slitPlane_ne_zero (hslit' x ξ hξ)
    -- `R ∘ R` is an operator of order `m` with the principal symbol of `Λ`.
    have hm : m * 2⁻¹ + m * 2⁻¹ = m := by ring
    have hRR := comp_mem_sectionClassicalPseudodifferentialOperators hR hR
    rw [hm] at hRR
    have hRRσ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
        sectionClassicalPrincipalSymbol m (R ∘ₗ R) x ξ =
          sectionClassicalPrincipalSymbol m Λ x ξ := by
      have h := sectionClassicalPrincipalSymbol_comp hR hR x ξ
      rw [hm] at h
      rw [h, hRσ', hΛσ, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, smul_smul,
        ← sq]
      simp [a']
    -- So the index of `Λ` is that of `R ∘ R`, twice that of `R`.
    have hΛe := isSectionClassicalElliptic_of_sectionClassicalPrincipalSymbol_eq_smul_id hΛσ
      fun x ξ hξ ↦ Complex.slitPlane_ne_zero (hslit x ξ hξ)
    have hcomp := hRe.index_sectionChartSobolevExtension_comp (t := t) (hρ := hρ) (b := b)
      (t' := t) (hχ := hρ) (b' := b) (t'' := t) (hσ := hρ) (b'' := b) hR hR hRe hψ hρψ hψ hρψ hψ hρψ
      s
    rw [hRe.index_sectionChartSobolevExtension_eq hR hψ hρψ hψ hρψ s (s - m * 2⁻¹),
      show s - m * 2⁻¹ - m * 2⁻¹ = s - m by ring] at hcomp
    rw [← hΛe.index_sectionChartSobolevExtension_eq_of_sectionClassicalPrincipalSymbol_eq hΛ hRR
      hRRσ hψ hρψ hψ hρψ s, hcomp, ← two_mul, pow_succ']
    exact mul_dvd_mul_left 2 (ih hR ha' hslit' hRσ')

/-- **Operators with a scalar principal symbol in the slit plane have index zero.** On a compact
manifold, let `Λ : Γ(E) → Γ(E)` be a classical pseudodifferential operator of order `m` whose
principal symbol is `σ_m(Λ)(x, ξ) = a(x, ξ) • 1`, for a smooth positively homogeneous function `a`
of degree `m` on the cotangent bundle with values in the slit plane `ℂ \ (-∞, 0]` at nonzero
covectors, for instance a real positive one. Then `Λ` is elliptic
(`TauCeti.isSectionClassicalElliptic_of_sectionClassicalPrincipalSymbol_eq_smul_id`), and its
extension `H^s(M; E) → H^{s - m}(M; E)` has index `0`, for every real `s` and any two choices of
chart and frame data for `E`. -/
theorem index_sectionChartSobolevExtension_eq_zero_of_sectionClassicalPrincipalSymbol_eq_smul_id
    {ν₂ μ₂ : Type*} [Fintype ν₂] [Fintype μ₂]
    {e₂ : ν₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂ : ∀ j, e₂ j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ₂ : ∀ j, 𝓓(⟨(e₂ j).target, (e₂ j).open_target⟩, ℝ)} {t₂ : ν₂ → Trivialization V (π V E)}
    [∀ j, MemTrivializationAtlas (t₂ j)] {χ₂ : ν₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂ j).baseSet} {b₂ : Module.Basis μ₂ ℂ V}
    (hΛ : Λ ∈ sectionClassicalPseudodifferentialOperators m)
    (ha : a ∈ homogeneousCotangentSymbols n M m)
    (hslit : ∀ x ξ, ξ ≠ 0 → a x ξ ∈ Complex.slitPlane)
    (hΛσ : ∀ x ξ, sectionClassicalPrincipalSymbol m Λ x ξ = a x ξ • LinearMap.id)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ₂ : ∀ x, ∑ j, (e₂ j).cutoffPullback (he₂ j) (φ₂ j) 1 x = 1)
    (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂ j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he₂ φ₂ t₂ χ₂ hχ₂ b₂ Λ s (s - m)).index = 0 := by
  -- Reduce to the same data on both sides; there the index is divisible by `2 ^ k` for `k` its
  -- absolute value, which exceeds it.
  rw [index_sectionChartSobolevExtension_congr_eq_of_mem (t := t) (hρ := hρ) (b := b) (t' := t)
    (hχ := hρ) (b' := b) (t₂ := t) (hρ₂ := hρ) (b₂ := b) (t₂' := t₂) (hχ₂ := hχ₂) (b₂' := b₂) hΛ
    hψ hρψ hψ hρψ hψ hρψ hφ₂ hχφ₂ le_rfl]
  set i := (sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b Λ s (s - m)).index
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (two_pow_dvd_index_sectionChartSobolevExtension_of_eq_smul_id hψ hρψ i.natAbs hΛ ha hslit hΛσ s)
    (by simpa [Int.natAbs_pow] using Nat.lt_two_pow_self)

end ScalarSymbol

/-! ### Homotopies of principal symbols -/

section Homotopy

variable {X : Type*} [TopologicalSpace X] {a : X → sectionHomogeneousCotangentSymbols n V E W F m}

end Homotopy

/-! ### Direct sums -/

section DirectSum

variable {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : M → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module ℝ (E₂ x)] [∀ x, Module ℂ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : M → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, AddCommGroup (F₂ x)]
  [∀ x, Module ℝ (F₂ x)] [∀ x, Module ℂ (F₂ x)] [∀ x, TopologicalSpace (F₂ x)]
  [FiberBundle W₂ F₂] [VectorBundle ℝ W₂ F₂] [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n)]
  {P₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯}
  {κ₂ ι₂ ν₂ μ₂ : Type*} [Fintype κ₂] [Fintype ι₂] [Fintype ν₂] [Fintype μ₂]
  {e₂ : κ₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)} {t₂ : κ₂ → Trivialization V₂ (π V₂ E₂)}
  [∀ i, MemTrivializationAtlas (t₂ i)] {ρ₂ : κ₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet} {b₂ : Module.Basis ι₂ ℂ V₂}
  {e₂' : ν₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
  {t₂' : ν₂ → Trivialization W₂ (π W₂ F₂)} [∀ j, MemTrivializationAtlas (t₂' j)]
  {χ₂ : ν₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet} {b₂' : Module.Basis μ₂ ℂ W₂}
  {κ₃ ι₃ ν₃ μ₃ : Type*} [Fintype κ₃] [Fintype ι₃] [Fintype ν₃] [Fintype μ₃]
  {e₃ : κ₃ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₃ : ∀ i, e₃ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ₃ : ∀ i, 𝓓(⟨(e₃ i).target, (e₃ i).open_target⟩, ℝ)}
  {t₃ : κ₃ → Trivialization (V × V₂) (π (V × V₂) (E ×ᵇ E₂))}
  [∀ i, MemTrivializationAtlas (t₃ i)] {ρ₃ : κ₃ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ₃ : ∀ i, tsupport (ρ₃ i) ⊆ (t₃ i).baseSet} {b₃ : Module.Basis ι₃ ℂ (V × V₂)}
  {e₃' : ν₃ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he₃' : ∀ j, e₃' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₃ : ∀ j, 𝓓(⟨(e₃' j).target, (e₃' j).open_target⟩, ℝ)}
  {t₃' : ν₃ → Trivialization (W × W₂) (π (W × W₂) (F ×ᵇ F₂))}
  [∀ j, MemTrivializationAtlas (t₃' j)] {χ₃ : ν₃ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ₃ : ∀ j, tsupport (χ₃ j) ⊆ (t₃' j).baseSet} {b₃' : Module.Basis μ₃ ℂ (W × W₂)}

namespace IsSectionClassicalElliptic

end IsSectionClassicalElliptic

end DirectSum

end TauCeti
