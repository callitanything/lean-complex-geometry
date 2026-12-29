/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/LinearPMap/HilbertComplex/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.Algebra.Module.LinearPMap.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# The Hodge decomposition of a Hilbert complex

Let `d₀ : E →ₗ.[𝕜] F` and `d₁ : F →ₗ.[𝕜] G` be densely defined partial linear maps between
Hilbert spaces, with `d₁` closed and `range d₀ ≤ ker d₁`. This is one segment of a Hilbert complex,
in the sense of Brüning and Lesch; the model is the `L²` de Rham complex, where `d₀` and `d₁` are
the weak exterior derivative in two consecutive degrees. The **harmonic space**
`LinearPMap.harmonicSpace d₀ d₁ = ker d₁ ⊓ ker d₀†` consists of the vectors that are closed for the
complex and coclosed for its adjoint. This file proves the **Hodge decomposition**

`F = closure (range d₀) ⊕ harmonicSpace d₀ d₁ ⊕ closure (range d₁†)`,

an orthogonal decomposition. The characterization of closed ranges by a **Poincaré inequality**,
`LinearPMap.isClosed_range_iff_exists_norm_le_mul_norm`, holds for any closed operator and is in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedRange`.

The pair has the **compactness property** with weight `ε : F →L[𝕜] F`,
`LinearPMap.CompactProperty d₀ d₁ ε`, when the vectors `u` of `dom d₁` with `ε u ∈ dom d₀†` and
`u`, `d₁ u` and `d₀† (ε u)` of norm at most one form a relatively compact subset of `F`. For
`ε = id`, this says that `dom d₁ ∩ dom d₀†`, with its graph norm, embeds compactly into `F`. For a
complex with this property at `ε = id`, the ranges of `d₁` and `d₀†` are closed, with Poincaré
inequalities for `d₀†` and `d₁`, and so is the range of `d₀` when `d₀` is closed; the harmonic
space is finite dimensional. On a bounded Lipschitz domain, the
compactness property of the `L²` de Rham complex is the content of Picard's compactness theorem.
These are the consequences of the compactness property in Arnold, Falk and Winther (2010),
§3.1.3.

For bounded operators with closed range, the decomposition of the kernel is
`ContinuousLinearMap.range_sup_ker_inf_ker_adjoint`. Here the operators are unbounded, as the
exterior derivative is on `L²` forms, so the decomposition uses the closures of the ranges, and
needs no closed range assumption. It rests on the descriptions of closures of ranges as
orthogonal complements of kernels, `LinearPMap.topologicalClosure_range_eq_orthogonal_ker_adjoint`
and `LinearPMap.topologicalClosure_range_adjoint_eq_orthogonal_ker`, in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint`.

## Main results

* `LinearPMap.range_adjoint_adjoint_le_ker`, `LinearPMap.range_adjoint_le_ker_adjoint`: for a
  complex, `range d₀†† ≤ ker d₁` and the adjoint maps form a complex, `range d₁† ≤ ker d₀†`.
* `LinearPMap.harmonicSpace_eq_orthogonal_sup`: the harmonic space is the orthogonal complement of
  `closure (range d₀) ⊔ closure (range d₁†)`.
* `LinearPMap.topologicalClosure_range_sup_harmonicSpace`: for a complex, the kernel of `d₁` is
  `closure (range d₀) ⊔ harmonicSpace d₀ d₁`, the weak Hodge decomposition of the closed vectors.
* `LinearPMap.topologicalClosure_range_sup_harmonicSpace_sup_topologicalClosure_range_adjoint`:
  the three summands of the Hodge decomposition span `F`; the three orthogonality relations are
  `LinearPMap.isOrtho_topologicalClosure_range_harmonicSpace`,
  `LinearPMap.isOrtho_harmonicSpace_topologicalClosure_range_adjoint` and
  `LinearPMap.isOrtho_topologicalClosure_range_topologicalClosure_range_adjoint`.
* `LinearPMap.range_sup_harmonicSpace_of_isClosed` and
  `LinearPMap.range_sup_harmonicSpace_sup_range_adjoint_of_isClosed`: when the ranges are closed,
  the two decompositions hold without closures.
* `LinearPMap.dense_adjoint_domain_inf_domain`: for a complex, `dom d₀† ∩ dom d₁`, the domain on
  which the compactness property is stated, is dense.
* `LinearPMap.compactProperty_iff_tendsto_subseq`: the compactness property in terms of
  sequences, which have convergent subsequences when bounded in the graph norm.
* `LinearPMap.CompactProperty.isClosed_range_left` and
  `LinearPMap.CompactProperty.isClosed_range_right`: the compactness property at `ε = id` closes
  the ranges of `d₀` and `d₁`.
* `LinearPMap.CompactProperty.finiteDimensional_harmonicSpace`: the compactness property at
  `ε = id` makes the harmonic space finite dimensional.

## References

* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus: from Hodge theory to
  numerical stability*, Bull. Amer. Math. Soc. 47 (2010), §3.1.
* D. N. Arnold, R. S. Falk, R. Winther, *Finite element exterior calculus, homological techniques,
  and applications*, Acta Numerica 15 (2006), §3.
* J. Brüning, M. Lesch, *Hilbert complexes*, J. Funct. Anal. 108 (1992).
-/

public section

noncomputable section

open Filter Topology

namespace LinearPMap

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-! ### The harmonic space and the Hodge decomposition -/

section Hodge

variable [CompleteSpace E] {d₀ : E →ₗ.[𝕜] F} {d₁ : F →ₗ.[𝕜] G}

variable (d₀ d₁) in
/-- The **harmonic space** `ker d₁ ⊓ ker d₀†` of a pair of composable partial linear maps
`d₀ : E →ₗ.[𝕜] F` and `d₁ : F →ₗ.[𝕜] G`: the vectors of `F` that are closed for `d₁` and coclosed
for the adjoint of `d₀`. -/
def harmonicSpace : Submodule 𝕜 F :=
  d₁.ker ⊓ d₀†.ker

/-- The harmonic space is the intersection of the kernel of `d₁` with the kernel of `d₀†`. -/
theorem harmonicSpace_def : harmonicSpace d₀ d₁ = d₁.ker ⊓ d₀†.ker :=
  (rfl)

@[simp]
theorem mem_harmonicSpace_iff {x : F} : x ∈ harmonicSpace d₀ d₁ ↔ x ∈ d₁.ker ∧ x ∈ d₀†.ker :=
  Submodule.mem_inf

/-- The harmonic space is closed when `d₁` is closed and `d₀` is densely defined. -/
theorem isClosed_harmonicSpace (hd₀ : Dense (d₀.domain : Set E)) (hc₁ : d₁.IsClosed) :
    _root_.IsClosed (harmonicSpace d₀ d₁ : Set F) :=
  hc₁.isClosed_ker.inter (adjoint_isClosed hd₀).isClosed_ker

/-- In a complex, `v - P v` lies in the kernel of `d₀†`, where `P` is the orthogonal projection
onto the closed subspace `ker d₁`: `(ker d₁)ᗮ ≤ (range d₀)ᗮ = ker d₀†`. -/
theorem sub_starProjection_mem_ker_adjoint (hd₀ : Dense (d₀.domain : Set E))
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker) [d₁.ker.HasOrthogonalProjection] (v : F) :
    v - d₁.ker.starProjection v ∈ d₀†.ker := by
  rw [← orthogonal_range_eq_ker_adjoint hd₀]
  exact Submodule.orthogonal_le hcomplex (d₁.ker.sub_starProjection_mem_orthogonal v)

/-- In a complex, the orthogonal projection `P` onto `ker d₁` maps `dom d₀†` into itself, hence
into `dom d₀† ∩ ker d₁`. -/
theorem starProjection_mem_adjoint_domain (hd₀ : Dense (d₀.domain : Set E))
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker) [d₁.ker.HasOrthogonalProjection] {v : F}
    (hv : v ∈ d₀†.domain) : d₁.ker.starProjection v ∈ d₀†.domain := by
  simpa using d₀†.domain.sub_mem hv
    (d₀†.ker_le_domain (sub_starProjection_mem_ker_adjoint hd₀ hcomplex v))

/-- **`dom d₀† ∩ dom d₁` is dense** in a complex `range d₀ ≤ ker d₁` with `d₀` densely defined and
closable and `d₁` closed and densely defined. With `P` the orthogonal projection onto `ker d₁`, it
contains `P a + (b - P b)` for `a ∈ dom d₀†` and `b ∈ dom d₁`. -/
theorem dense_adjoint_domain_inf_domain [CompleteSpace F] (hd₀ : Dense (d₀.domain : Set E))
    (hc₀ : d₀.IsClosable) (hc₁ : d₁.IsClosed) (hd₁ : Dense (d₁.domain : Set F))
    (hcomplex : LinearMap.range d₀.toFun ≤ d₁.ker) :
    Dense ((d₀†.domain ⊓ d₁.domain : Submodule 𝕜 F) : Set F) := by
  have := hc₁.isClosed_ker.completeSpace_coe
  let P := d₁.ker.starProjection
  let φ : F × F → F := fun p ↦ P p.1 + (p.2 - P p.2)
  have hφ : Continuous φ :=
    (P.continuous.comp continuous_fst).add
      (continuous_snd.sub (P.continuous.comp continuous_snd))
  have hsurj : Function.Surjective φ := fun z ↦ ⟨(z, z), add_sub_cancel _ _⟩
  refine (hsurj.denseRange.dense_image hφ ((dense_adjoint_domain hc₀).prod hd₁)).mono ?_
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  refine (d₀†.domain ⊓ d₁.domain).add_mem (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
    (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
  · exact starProjection_mem_adjoint_domain hd₀ hcomplex ha
  · exact d₁.ker_le_domain (d₁.ker.starProjection_apply_mem a)
  · exact d₀†.ker_le_domain (sub_starProjection_mem_ker_adjoint hd₀ hcomplex b)
  · exact d₁.domain.sub_mem hb (d₁.ker_le_domain (d₁.ker.starProjection_apply_mem b))

end Hodge

/-! ### The compactness property -/

section Compact

variable [CompleteSpace E] {d₀ : E →ₗ.[𝕜] F} {d₁ : F →ₗ.[𝕜] G} {ε : F →L[𝕜] F}

end Compact

end LinearPMap
