/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/LinearPMap/SelfAdjoint.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.SmulSub
public import TauCeti.Analysis.Normed.Operator.LinearPMap.SmulSub
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Analysis.Calculus.Bilinear

/-!
# Formally self-adjoint partial linear maps and their shifts

For a formally self-adjoint partial linear map `A` on an inner-product space over an `RCLike`
field `𝕜` (Mathlib's `LinearPMap.IsFormalAdjoint A A`, the symmetric operators), the quadratic
form `⟪x, A x⟫` is real, so for a scalar `c` the shift `x ↦ c • x - A x` satisfies

`‖c • x - A x‖² = (im c)² ‖x‖² + ‖re c • x - A x‖²`.

For `im c ≠ 0` the shift is therefore bounded below by `|im c|`; if `A` is closed, its range is
closed (`LinearPMap.isClosed_range_smul_sub_of_norm_le`).  When `A` is self-adjoint, the range of a
shift that is bounded below is also dense, because a vector orthogonal to it is an eigenvector of
`A†` for the eigenvalue `conj c`
(`LinearPMap.forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq`):
for real `c` the lower bound excludes such an eigenvector, and for nonreal `c` so does symmetry, a
symmetric operator having no nonreal eigenvalue
(`LinearPMap.IsFormalAdjoint.eq_zero_of_apply_eq_smul`).  Hence every shift of a self-adjoint
operator that is bounded below, at a real or nonreal scalar, is surjective
(`IsSelfAdjoint.smul_sub_surjective_of_norm_le`); in particular every nonreal shift is bijective
with bounded inverse (`IsSelfAdjoint.smul_sub_bijective`), so the resolvent set contains every
nonreal point.  The shifts `± i - A` are the classical deficiency operators, and
their surjectivity is the range condition that makes `± i • A` m-dissipative.

The file also provides the formal-adjointness and quadratic-form API of self-adjoint partial
linear maps used by the semigroup development.

## Main results

* `LinearPMap.IsFormalAdjoint.add`: formal adjointness is preserved by sums; in particular a sum
  of symmetric partial linear maps is symmetric.
* `IsSelfAdjoint.isFormalAdjoint`: a self-adjoint partial linear map is formally self-adjoint.
* `LinearPMap.mem_graph_adjoint_iff`: for densely defined `A`, `(x, y)` lies on the graph of `A†`
  exactly when `⟪y, z⟫ = ⟪x, A z⟫` for every `z` in the domain of `A`, and
  `IsSelfAdjoint.mem_graph_iff_forall_inner_eq`: its self-adjoint case.
* `LinearPMap.IsFormalAdjoint.im_inner_self_apply`: the quadratic form of a formally self-adjoint
  map is real.
* `LinearPMap.IsFormalAdjoint.re_inner_apply_eq_zero_iff` and
  `LinearPMap.IsFormalAdjoint.ker_eq_bot_of_mul_re_inner_le`: the quadratic form of a symmetric
  operator with dense domain, `0 ≤ re ⟪A u, u⟫` and `ker A = 0` is definite, so a form dominating
  it has trivial kernel.
* `LinearPMap.IsFormalAdjoint.norm_smul_sub_sq`: the square-sum identity for a shift, and the
  graph-norm lower bounds `abs_im_mul_norm_le_norm_smul_sub` (equivalently the resolvent bound
  `norm_le_inv_abs_im_mul_norm_smul_sub`) and `norm_apply_le_mul_norm_smul_sub`.
* `LinearPMap.IsFormalAdjoint.norm_apply_sq_le`: the interpolation inequality
  `‖A x‖ ^ 2 ≤ ‖x‖ ‖A (A x)‖` of a symmetric map.
* `LinearPMap.IsFormalAdjoint.two_mul_re_inner_sub_le`: the variational inequality of a
  symmetric map bounded below by `t`, with the quadratic form of the real shift `A - t` computed
  by `LinearPMap.re_inner_apply_sub_smul_self`.
* `LinearPMap.sub_mul_norm_le_norm_smul_sub` and `LinearPMap.norm_apply_le_max_mul_norm_smul_sub`:
  for a map bounded below by `γ` and real `t`, the shift `t - A` dominates `(γ - t) ‖x‖`, and
  for `t < γ` also `‖A x‖ / max 1 (|γ| / (γ - t))`.
* `LinearPMap.IsFormalAdjoint.eq_zero_of_apply_eq_smul`: a formally self-adjoint map has no
  eigenvector for a nonreal eigenvalue,
  `LinearPMap.IsFormalAdjoint.inner_apply_eq_mul_inner`: pairing an eigenvector `v` for `c` with
  `A x` gives `c * ⟪v, x⟫`, `LinearPMap.IsFormalAdjoint.inner_eq_zero_of_apply_eq_smul`: its
  eigenvectors for distinct eigenvalues are orthogonal, and
  `LinearPMap.IsFormalAdjoint.inner_commutator_eq_zero_of_apply_eq_smul`: an eigenvector of `A`
  has zero commutator expectation with any `B : E →ₗ.[𝕜] E` on `D(AB) ∩ D(BA)`.
* `LinearPMap.forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq`: a vector is orthogonal
  to the range of the shift `c • x - A x` exactly when it is an eigenvector of the adjoint `A†` for
  the eigenvalue `conj c`, and
  `LinearPMap.denseRange_smul_sub_iff`: the shift has dense range exactly when `A†` has no nonzero
  eigenvector for `conj c`.
* `LinearPMap.orthogonal_range_eq_ker_adjoint`: for a densely defined `T`,
  `(range T)ᗮ = ker T†`, and `LinearPMap.topologicalClosure_range_eq_orthogonal_ker_adjoint`:
  `closure (range T) = (ker T†)ᗮ`; for a closed densely defined `T`,
  `LinearPMap.orthogonal_range_adjoint_eq_ker`: `(range T†)ᗮ = ker T` and
  `LinearPMap.topologicalClosure_range_adjoint_eq_orthogonal_ker`: `closure (range T†) = (ker T)ᗮ`.
* `LinearPMap.IsFormalAdjoint.range_le_orthogonal_ker` and `IsSelfAdjoint.orthogonal_range_eq_ker`:
  the range of a formal adjoint `S` of `T` is orthogonal to `ker T` (so the range of a symmetric
  map is orthogonal to its kernel, and `range T† ≤ (ker T)ᗮ`), and for a self-adjoint map
  `(range A)ᗮ = ker A`; `LinearPMap.range_adjoint_le_orthogonal_ker` and
  `LinearPMap.disjoint_range_adjoint_ker`: for every partial map `T`, dense or not,
  `range T† ≤ (ker T)ᗮ`, so `range T†` meets `ker T` only in `0`, and
  `LinearPMap.exists_mem_graph_of_mem_ker_of_mem_map_sup_range_adjoint` uses this to drop the
  `range S†` part of a vector of `ker S` when `range T ≤ ker S`;
  `LinearPMap.exists_coe_eq_sub_starProjection` removes the kernel
  component of a vector of the domain without changing its image.
* `LinearPMap.IsFormalAdjoint.mem_orthogonal_ker_of_apply_eq_smul`: an eigenvector of a
  symmetric map for a nonzero eigenvalue is orthogonal to the kernel.
* `IsSelfAdjoint.range_eq_orthogonal_ker`, `IsSelfAdjoint.exists_apply_eq_iff_mem_orthogonal_ker`
  and `IsSelfAdjoint.isCompl_ker_range`: for a self-adjoint operator with closed range on a
  Hilbert space, the range is `(ker A)ᗮ` (the Fredholm alternative), `A u = f` is solvable exactly
  when `f ⊥ ker A`, and `E = ker A ⊕ range A` is an orthogonal splitting.
* `IsSelfAdjoint.map_mem_orthogonal_ker_of_intertwines` and
  `IsSelfAdjoint.starProjection_ker_map_of_intertwines`: a continuous map `J`, possibly between
  spaces over different fields, with `A (J v) = J (T v)` on the domain of a self-adjoint `T` and
  `A` symmetric, sends `(ker T)ᗮ` into `(ker A)ᗮ`, and, if additive, carries the orthogonal
  projection onto `ker T` to that onto `ker A`. The example is `1 ⊗ ·` from a real operator to a
  complex one restricting to it.
* `IsSelfAdjoint.denseRange_smul_sub_of_norm_le` and
  `IsSelfAdjoint.smul_sub_surjective_of_norm_le`: the range of a shift of a self-adjoint operator
  that is bounded below is dense, and is the whole space.
* `LinearPMap.IsFormalAdjoint.isClosed_range_smul_sub`, `IsSelfAdjoint.denseRange_smul_sub` and
  `IsSelfAdjoint.smul_sub_surjective`: the range of a nonreal shift is closed (closed symmetric
  operator), dense and the whole space (self-adjoint operator).
* `LinearPMap.IsFormalAdjoint.smul_sub_injective` and `IsSelfAdjoint.smul_sub_bijective`: a
  nonreal shift is injective, and bijective for a self-adjoint operator.
* `LinearPMap.deficiencySubspace S z`: the deficiency subspace `N_z(S)`, the orthogonal complement
  of the range of the shift `conj z - S`; `LinearPMap.mem_deficiencySubspace_iff_adjoint`: for
  densely defined `S` on a Hilbert space it is the eigenspace `ker (S† - z)`;
  `LinearPMap.deficiencySubspace_eq_bot_iff_denseRange`: on a Hilbert space it vanishes exactly
  when `conj z - S` has dense range, and
  `LinearPMap.IsFormalAdjoint.deficiencySubspace_eq_bot_iff_smul_sub_surjective`: for closed
  symmetric `S` and nonreal `z` it vanishes exactly when `conj z - S` is surjective.
* `LinearPMap.adjoint_smul`: the adjoint of a nonzero scalar multiple is the conjugate multiple of
  the adjoint; `dense_domain_of_adjoint_eq_neg` and `isSelfAdjoint_smul_of_adjoint_eq_neg`: a
  skew-adjoint partial linear map has dense domain, and its multiple by a nonzero purely imaginary
  scalar is self-adjoint.
* `LinearPMap.IsFormalAdjoint.adjoint_eq_of_smul_sub_surjective`: a formal adjoint `B` of `A` is
  the adjoint `A†` when the conjugate shifts `c - A` and `conj c - B` are surjective;
  `IsFormalAdjoint.adjoint_eq_neg_of_surjective_sub_add` is the skew-symmetric case `B = -A`,
  `c = 1`.
* `LinearPMap.IsFormalAdjoint.isSelfAdjoint_of_surjective_smul_sub` and
  `LinearPMap.IsFormalAdjoint.dense_domain_of_surjective_smul_sub` (and the `A + c • I` forms
  `isSelfAdjoint_of_surjective_add_smul`, `dense_domain_of_surjective_add_smul`): the symmetric
  real-shift case `B = A`, `im c = 0`, where surjectivity of a single real shift makes `A`
  self-adjoint and densely defined.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Theorem VIII.3 (the basic criterion for self-adjointness).
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Chapter 5.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A self-adjoint partial linear map is formally self-adjoint on its domain. -/
theorem _root_.IsSelfAdjoint.isFormalAdjoint [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) : A.IsFormalAdjoint A := by
  have h := adjoint_isFormalAdjoint hA.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h

/-- The quadratic form of a formally self-adjoint partial linear map is real. -/
theorem IsFormalAdjoint.im_inner_self_apply {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A)
    (x : A.domain) : RCLike.im (inner 𝕜 (x : E) (A x)) = 0 := by
  apply RCLike.conj_eq_iff_im.mp
  calc
    (starRingEnd 𝕜) (inner 𝕜 (x : E) (A x)) = inner 𝕜 (A x) (x : E) :=
      inner_conj_symm (A x) (x : E)
    _ = inner 𝕜 (x : E) (A x) := hA x x

/-- **Deficiency vectors are adjoint eigenvectors.** For a densely defined partial linear map, a
vector is orthogonal to the range of the shift `c • x - A x` exactly when it lies in the domain of
the adjoint `A†`, which acts on it as multiplication by `conj c`. -/
theorem forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq [CompleteSpace E]
    {A : E →ₗ.[𝕜] E} (hdense : Dense (A.domain : Set E)) {c : 𝕜} {y : E} :
    (∀ x : A.domain, inner 𝕜 y (c • (x : E) - A x) = 0) ↔
      ∃ hy : y ∈ A†.domain, A† ⟨y, hy⟩ = (starRingEnd 𝕜) c • y := by
  refine ⟨fun h ↦ ?_, fun ⟨hy, hAy⟩ x ↦ ?_⟩
  · have hpair : ∀ x : A.domain, inner 𝕜 ((starRingEnd 𝕜) c • y) (x : E) = inner 𝕜 y (A x) := by
      intro x
      have hx := h x
      rw [inner_sub_right, sub_eq_zero] at hx
      rw [inner_smul_left, RCLike.conj_conj, ← hx, inner_smul_right]
    have hy : y ∈ A†.domain := mem_adjoint_domain_of_exists y ⟨_, hpair⟩
    exact ⟨hy, adjoint_apply_eq hdense ⟨y, hy⟩ hpair⟩
  · rw [inner_sub_right, inner_smul_right, ← adjoint_isFormalAdjoint hdense ⟨y, hy⟩ x, hAy,
      inner_smul_left, RCLike.conj_conj, sub_self]

/-- **Dense range of a shift.** For a densely defined partial linear map `A`, the shift
`x ↦ c • x - A x` has dense range exactly when the adjoint `A†` has no nonzero eigenvector for the
eigenvalue `conj c`: such eigenvectors are exactly the vectors orthogonal to the range. -/
theorem denseRange_smul_sub_iff [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hdense : Dense (A.domain : Set E)) {c : 𝕜} :
    DenseRange (fun x : A.domain => c • (x : E) - A x) ↔
      ∀ y : A†.domain, A† y = (starRingEnd 𝕜) c • (y : E) → (y : E) = 0 := by
  constructor
  · intro h y hy
    exact h.eq_zero_of_inner_left 𝕜
      ((forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq hdense).2 ⟨y.property, hy⟩)
  · intro h
    rw [DenseRange, ← A.coe_range_smulSub c]
    refine Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (Submodule.topologicalClosure_eq_top_iff.mpr ((Submodule.eq_bot_iff _).mpr fun y hy => ?_))
    have hortho : ∀ x : A.domain, inner 𝕜 y (c • (x : E) - A x) = 0 := fun x =>
      (Submodule.mem_orthogonal' _ y).mp hy _ (LinearMap.mem_range.mpr ⟨x, A.smulSub_apply c x⟩)
    obtain ⟨hy', hAy⟩ :=
      (forall_inner_smul_sub_eq_zero_iff_exists_adjoint_apply_eq hdense).1 hortho
    exact h ⟨y, hy'⟩ hAy

/-- **The cokernel of a densely defined operator is the kernel of its adjoint.** For a densely
defined partial linear map `T`, the orthogonal complement of its range is `ker T†`: a vector
orthogonal to the range lies in the domain of `T†` and is killed by it. -/
theorem orthogonal_range_eq_ker_adjoint [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] {T : E →ₗ.[𝕜] F} (hd : Dense (T.domain : Set E)) :
    (LinearMap.range T.toFun)ᗮ = T†.ker := by
  ext y
  rw [Submodule.mem_orthogonal', mem_ker_iff]
  constructor
  · intro hy
    have hpair : ∀ x : T.domain, inner 𝕜 (0 : E) (x : E) = inner 𝕜 y (T x) := fun x ↦ by
      rw [inner_zero_left]
      exact (hy _ (LinearMap.mem_range_self T.toFun x)).symm
    have hy' : y ∈ T†.domain := mem_adjoint_domain_of_exists y ⟨0, hpair⟩
    exact ⟨⟨y, hy'⟩, rfl, adjoint_apply_eq hd ⟨y, hy'⟩ hpair⟩
  · rintro ⟨z, rfl, hz⟩ _ ⟨x, rfl⟩
    exact (adjoint_isFormalAdjoint hd z x).symm.trans (by rw [hz, inner_zero_left])

/-- For a self-adjoint `A`, the orthogonal complement of the range is the kernel. -/
theorem _root_.IsSelfAdjoint.orthogonal_range_eq_ker [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) : (LinearMap.range A.toFun)ᗮ = A.ker := by
  conv_rhs => rw [← isSelfAdjoint_def.mp hA]
  exact orthogonal_range_eq_ker_adjoint hA.dense_domain

/-- **Fredholm alternative.** The range of a self-adjoint operator with closed range, for instance
one with compact resolvent (`LinearPMap.HasCompactResolvent.isClosed_range`), is the orthogonal
complement of its kernel. -/
theorem _root_.IsSelfAdjoint.range_eq_orthogonal_ker [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) (hR : _root_.IsClosed (LinearMap.range A.toFun : Set E)) :
    LinearMap.range A.toFun = A.kerᗮ := by
  rw [← hA.orthogonal_range_eq_ker, Submodule.orthogonal_orthogonal_eq_closure,
    hR.submodule_topologicalClosure_eq]

/-- **Solvability.** For a self-adjoint operator with closed range, `A u = f` has a solution
`u ∈ D(A)` exactly when `f` is orthogonal to the kernel of `A`. -/
theorem _root_.IsSelfAdjoint.exists_apply_eq_iff_mem_orthogonal_ker [CompleteSpace E]
    {A : E →ₗ.[𝕜] E} (hA : IsSelfAdjoint A)
    (hR : _root_.IsClosed (LinearMap.range A.toFun : Set E)) {f : E} :
    (∃ u : A.domain, A u = f) ↔ f ∈ A.kerᗮ := by
  rw [← hA.range_eq_orthogonal_ker hR, LinearMap.mem_range]
  rfl

section Intertwining

/-! ### Maps intertwining two operators

Let `J : E → K` be a map between inner product spaces, possibly over different fields, sending the
domain of `T` into that of `A` with `A (J v) = J (T v)`. If `T` is self-adjoint, `A` is symmetric
and `J` is continuous, it sends `(ker T)ᗮ` into `(ker A)ᗮ`; if `J` is moreover additive, it sends
`ker T` into `ker A` (`LinearPMap.map_mem_ker_of_intertwines`) and so carries the orthogonal
projection onto `ker T` to that onto `ker A`. The main example is `1 ⊗ · : E → ℂ ⊗ E` for a real
self-adjoint operator `T` and a complex self-adjoint operator `A` restricting to it. -/

variable {𝕜' K 𝓕 : Type*} [RCLike 𝕜'] [NormedAddCommGroup K] [InnerProductSpace 𝕜' K]
  {T : E →ₗ.[𝕜] E} {A : K →ₗ.[𝕜'] K}

variable [FunLike 𝓕 E K] [AddMonoidHomClass 𝓕 E K] [ContinuousMapClass 𝓕 E K] {J : 𝓕}

end Intertwining

section Range

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace E]
  [CompleteSpace F] {T : E →ₗ.[𝕜] F}

end Range

/-- The real quadratic form of a real shift: `re ⟪A x - t • x, x⟫ = re ⟪A x, x⟫ - t ‖x‖ ^ 2`. -/
theorem re_inner_apply_sub_smul_self (A : E →ₗ.[𝕜] E) (t : ℝ) (x : A.domain) :
    RCLike.re (inner 𝕜 (A x - (t : 𝕜) • (x : E)) (x : E)) =
      RCLike.re (inner 𝕜 (A x) (x : E)) - t * ‖(x : E)‖ ^ 2 := by
  simp [inner_sub_left, inner_smul_left]

/-- **A real shift of a semibounded map is bounded below.** If `γ ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` on the
domain of `A`, then `(γ - t) ‖x‖ ≤ ‖t • x - A x‖` for every real `t`. -/
theorem sub_mul_norm_le_norm_smul_sub {A : E →ₗ.[𝕜] E} {γ : ℝ}
    (hγ : ∀ x : A.domain, γ * ‖(x : E)‖ ^ 2 ≤ RCLike.re (inner 𝕜 (A x) (x : E))) (t : ℝ)
    (x : A.domain) : (γ - t) * ‖(x : E)‖ ≤ ‖(t : 𝕜) • (x : E) - A x‖ := by
  have hle := re_inner_le_norm (𝕜 := 𝕜) (A x - (t : 𝕜) • (x : E)) (x : E)
  rw [re_inner_apply_sub_smul_self, norm_sub_rev] at hle
  rcases (norm_nonneg (x : E)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by nlinarith [hγ x]) hpos

section Deficiency

variable {S : E →ₗ.[𝕜] E} {z : 𝕜}

end Deficiency

/-- **A symmetric operator has no nonreal eigenvalue**: the quadratic form at an eigenvector for
`c` is `c * ‖x‖²`, whose imaginary part vanishes only if `x = 0`. -/
theorem IsFormalAdjoint.eq_zero_of_apply_eq_smul {A : E →ₗ.[𝕜] E} (hA : A.IsFormalAdjoint A)
    {c : 𝕜} (hc : RCLike.im c ≠ 0) {x : A.domain} (h : A x = c • (x : E)) : (x : E) = 0 := by
  have him := hA.im_inner_self_apply x
  rw [h, inner_smul_right] at him
  simp only [RCLike.mul_im, inner_self_im, inner_self_eq_norm_sq, mul_zero,
    zero_add] at him
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp him).resolve_left hc))

/-- **The range of a shift bounded below is dense.** If a shift `x ↦ c • x - A x` of a
self-adjoint partial linear map dominates `K * ‖x‖` for some `K > 0`, its range is dense: a vector
orthogonal to the range is an eigenvector of `A` for the eigenvalue `conj c`, which is excluded by
the lower bound when `c` is real and by symmetry when `c` is nonreal. -/
theorem _root_.IsSelfAdjoint.denseRange_smul_sub_of_norm_le [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) {c : 𝕜} {K : ℝ} (hK : 0 < K)
    (hbound : ∀ x : A.domain, K * ‖(x : E)‖ ≤ ‖c • (x : E) - A x‖) :
    DenseRange (fun x : A.domain => c • (x : E) - A x) := by
  refine (denseRange_smul_sub_iff hA.dense_domain).mpr fun y hAy => ?_
  obtain ⟨z, hz, hAz⟩ := LinearPMap.exists_of_le (LinearPMap.isSelfAdjoint_def.mp hA).le y
  have hz' : (y : E) = (z : E) := hz
  have heig : A z = (starRingEnd 𝕜) c • (z : E) := by rw [← hAz, hAy, hz']
  rw [hz']
  by_cases hc : RCLike.im c = 0
  · have h0 : c • (z : E) - A z = 0 := by
      rw [heig, RCLike.conj_eq_iff_im.mpr hc, sub_self]
    have h := hbound z
    rw [h0, norm_zero] at h
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hK)
  · refine hA.isFormalAdjoint.eq_zero_of_apply_eq_smul ?_ heig
    rw [RCLike.conj_im]
    exact neg_ne_zero.mpr hc

/-- **A shift of a self-adjoint partial linear map that is bounded below is surjective**: its
range is closed and dense. -/
theorem _root_.IsSelfAdjoint.smul_sub_surjective_of_norm_le [CompleteSpace E] {A : E →ₗ.[𝕜] E}
    (hA : IsSelfAdjoint A) {c : 𝕜} {K : ℝ} (hK : 0 < K)
    (hbound : ∀ x : A.domain, K * ‖(x : E)‖ ≤ ‖c • (x : E) - A x‖) :
    Function.Surjective (fun x : A.domain => c • (x : E) - A x) := by
  intro y
  have hrange : Set.range (fun x : A.domain => c • (x : E) - A x) = Set.univ := by
    rw [← (isClosed_range_smul_sub_of_norm_le hA.isClosed hK hbound).closure_eq,
      (hA.denseRange_smul_sub_of_norm_le hK hbound).closure_range]
  rw [← Set.mem_range, hrange]
  exact Set.mem_univ y

/-! ## Real-shift self-adjointness criterion -/

end LinearPMap

end
