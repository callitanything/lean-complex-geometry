/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/LinearPMap/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.LinearPMap

/-!
# Basic lemmas on partial linear maps

General lemmas on `LinearPMap` that Mathlib does not provide.

## Main results

* `LinearPMap.comp_domain` and `LinearPMap.comp_apply`: the source domain and action of
  admitted semilinear composition.

* `LinearPMap.apply_smul_sub`: a partial semilinear map is semilinear on its domain.

* `LinearPMap.congr_fun`: the value-level part of `LinearPMap.ext_iff`, with the two domain
  memberships as explicit arguments.
* `LinearPMap.neg_smul` and `LinearPMap.smul_neg`: a negation moves through a scalar multiple.
* `LinearPMap.apply_eq_neg_smul_of_anticommute`: a linear map preserving `A.domain` and
  anticommuting with `A` negates eigenvalues on eigenvectors.
* `LinearPMap.eq_of_le_of_smul_sub_surjective_of_injective`: an extension `B` of `A` equals `A`
  when `lambda • I - A` is surjective and `lambda • I - B` is injective.
* `LinearPMap.vadd_eq_add_toPMap_top`: `T +ᵥ A` is the sum `A + T.toPMap ⊤`.
* `LinearPMap.exists_eq_add_smul_supSpanSingleton`: every vector of the domain of
  `f.supSpanSingleton x y hx` is `s + c • x` with `s` in the domain of `f`, sent to `f s + σ c • y`.
* `LinearPMap.supSpanSingleton_injective`: extending an injective partial map by `x ↦ y` with `y`
  outside its range keeps it injective.
* `LinearPMap.mem_ker_iff_mem_graph`: the kernel consists of the vectors `x` with `(x, 0)` in the
  graph.
* `LinearPMap.exists_apply_eq_iff_mem_graph`: `x` lies in the domain with value `y` exactly when
  `(x, y)` lies in the graph.
* `LinearPMap.mem_graph_add_iff`: the graph of a sum `f + g`, defined on the intersection of the
  domains.
* `LinearPMap.apply_mem_domain_of_anticommute`, `LinearPMap.apply_apply_eq_neg_apply_apply` and
  `LinearPMap.apply_mem_ker_of_anticommute`: an operator anticommuting with `Γ` has `Γ`-invariant
  domain and kernel, and `D (Γ x) = -Γ (D x)`.
* `LinearPMap.map_mem_ker_of_intertwines`: a zero-preserving map `J`, possibly between modules
  over different rings, with `A (J v) = J (T v)` on the domain of `T` sends `ker T` into `ker A`.
-/

public section

namespace LinearPMap

variable {R S E F : Type*} [Ring R] [Ring S] {σ : R →+* S} [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module S F]

section Composition

variable {T G : Type*} [Ring T] [AddCommGroup G] [Module T G]
  {τ : S →+* T} {ρ : R →+* T} [RingHomCompTriple σ τ ρ]

end Composition

section supSpanSingleton

variable {K L : Type*} [DivisionRing K] [DivisionRing L] {σ : K →+* L} [Module K E] [Module L F]

end supSpanSingleton

/-- A vector lies in the kernel of a partial linear map exactly when `(x, 0)` lies in its graph. -/
theorem mem_ker_iff_mem_graph {M : Type*} [AddCommGroup M] [Module R M] (f : E →ₗ.[R] M) {x : E} :
    x ∈ f.ker ↔ (x, 0) ∈ f.graph := by
  simp [mem_ker_iff, eq_comm]

/-- A vector `x` lies in the domain of a partial linear map with value `y` exactly when `(x, y)`
lies in its graph. -/
theorem exists_apply_eq_iff_mem_graph {M : Type*} [AddCommGroup M] [Module R M] (f : E →ₗ.[R] M)
    {x : E} {y : M} : (∃ hx : x ∈ f.domain, f ⟨x, hx⟩ = y) ↔ (x, y) ∈ f.graph := by
  simp only [mem_graph_iff, Subtype.exists, exists_and_left, exists_eq_left]

/-- `(x, z)` lies on the graph of a sum `f + g` exactly when `z = a + b` for points `(x, a)` of
the graph of `f` and `(x, b)` of the graph of `g`. -/
theorem mem_graph_add_iff {M : Type*} [AddCommGroup M] [Module R M] (f g : E →ₗ.[R] M) {x : E}
    {z : M} : (x, z) ∈ (f + g).graph ↔
      ∃ a b, (x, a) ∈ f.graph ∧ (x, b) ∈ g.graph ∧ a + b = z := by
  simp only [← exists_apply_eq_iff_mem_graph]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨_, _, ⟨hx.1, rfl⟩, ⟨hx.2, rfl⟩, (add_apply f g ⟨x, hx⟩).symm⟩
  · rintro ⟨_, _, ⟨hf, rfl⟩, ⟨hg, rfl⟩, rfl⟩
    exact ⟨⟨hf, hg⟩, add_apply f g ⟨x, _⟩⟩

end LinearPMap

end
