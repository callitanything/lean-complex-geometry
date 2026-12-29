/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Fredholm/Parametric.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Constructions.Basic

/-!
# The parameter projection of a universal linearization

A transversality argument in Floer theory never perturbs a single equation; it perturbs a whole
family. One writes the equation as `f x l = 0` for `x` in a Banach space `E` of maps and `l` in a
Banach space `Λ` of parameters -- almost complex structures, Hamiltonians, metrics -- and studies
the **universal zero set** `{(x, l) | f x l = 0}` rather than any one fibre. Linearizing at a
solution turns that geometric picture into a purely linear one: the total derivative is a
continuous linear map `E × Λ →L[𝕜] F`, its restriction `D₁` to `E × 0` is the linearization of the
single equation at the fixed parameter, its restriction `D₂` to `0 × Λ` records how the equation
moves with the parameter, the kernel of the total derivative is the tangent space to the universal
zero set when the nonlinear hypotheses make that zero set a manifold (and is its candidate tangent
space in general), and the projection to `Λ` of that kernel is the linearization of "forget the
solution, remember the parameter".

This file analyses that projection. Writing the total derivative as a coproduct
`D₁.coprod D₂ : E × Λ →L[𝕜] F`, which by `ContinuousLinearMap.coprod_comp_inl_inr` is no loss of
generality, `ContinuousLinearMap.parameterProj D₁ D₂` is the restriction of `Prod.snd` to
`(D₁.coprod D₂).ker`, and the two theorems that transversality arguments run on are:

* the projection is **surjective exactly when `D₁` is**, provided the total linearization is
  surjective -- so a parameter is a regular value of the projection exactly when the equation it
  indexes is regular;
* when `E` has continuous addition and `Λ` continuous negation (for instance normed spaces, with
  no completeness) the projection is **Fredholm whenever `D₁` is Fredholm**;
  if the total linearization is surjective it has the **same index as `D₁`** -- so the
  parametrized problem carries the same expected dimension count as the unparametrized one.

Together these are the linear engine of the parametric transversality theorem (McDuff--Salamon,
*J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix A.3). A further step can feed the
projection to the Sard--Smale theorem of `TauCeti.Analysis.Fredholm.SardSmale`; besides a smooth
chart on the universal zero set, its residual-set conclusion requires real scalars, second
countability of the domain, and the stated `C^k` threshold. At a regular parameter,
`TauCeti.Analysis.Fredholm.LevelSet.Basic` supplies a chart modelled on a finite-dimensional
space whose dimension is the index of `D₁`. This file supplies only the linear half of that chain.

## The exact sequence

Everything below is read off one five-term exact sequence of `𝕜`-modules,
```text
0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁ → F ⧸ range (D₁.coprod D₂) → 0,
```
whose maps are `x ↦ (x, 0)` (`ContinuousLinearMap.kerCoprodHom`), the parameter projection,
the map induced by `D₂` (`ContinuousLinearMap.parameterToCoker`), and the canonical cokernel
map (`ContinuousLinearMap.cokerCoprodHom`). Its exactness is supplied by
`ContinuousLinearMap.exact_kerCoprodHom_parameterProj`,
`ContinuousLinearMap.exact_parameterProj_parameterToCoker`, and
`ContinuousLinearMap.exact_parameterToCoker_cokerCoprodHom`, with no surjectivity hypothesis.
For finite-dimensional `ker D₁`, `F ⧸ range D₁`, and `Λ`,
`ContinuousLinearMap.index_coprod` shows that adjoining the parameter directions increases
the index by `dim Λ`, whether or not the total linearization is surjective.

Exactness at `ker (D₁.coprod D₂)` says that the kernel of the projection is `ker D₁`: a point of
the universal zero set over a *fixed* parameter is a solution of the equation that parameter
indexes. Exactness at `Λ` says that the range of the projection consists of the parameter
directions whose infinitesimal effect `D₂ l` on the equation is already achievable by moving the
solution.

Surjectivity of the total linearization says exactly that `range D₁ ⊔ range D₂ = ⊤`, that is, that
the map from `Λ` to the cokernel of `D₁` is onto
(`ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective`). Extending
the truncated sequence `0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁`
by `→ 0` on the right then identifies the cokernel of the projection with the
cokernel of `D₁` (`ContinuousLinearMap.quotientRangeParameterProjEquiv`), and the surjectivity
criterion is the degenerate case of that identification.

The exact sequence and its algebraic identifications hold over any ring, with continuous addition
in `F`, as do the `finrank` identifications for the parameter projection. The finite-dimensionality
statements and rank-nullity formulas hold over division rings without any norm. The projection-index
statement also holds over any ring and needs neither completeness nor the Fredholm property, because
`ContinuousLinearMap.index` is a difference of two `Module.finrank`s and the sequence matches both
of them.

Enlarging the parameter space along `ι : Λ → Λ'` with `D₂' ∘ ι = D₂` enlarges the kernel of the
total linearization by the same quotient: `(x, l) ↦ (x, ι l)`
(`ContinuousLinearMap.kerCoprodMap`) and the parameter projection followed by the quotient map
form a short exact sequence `0 → ker (D₁.coprod D₂) → ker (D₁.coprod D₂') → Λ' ⧸ range ι → 0`
when `ι` is injective and `D₁.coprod D₂` is onto.

The Fredholm statement additionally assumes that `D₁` is Fredholm, that `E` and `Λ` are topological
`𝕜`-modules with `E` having continuous addition and `Λ` continuous negation (for instance normed
spaces), and that `F` has continuous addition. Its closed range is the preimage of the closed range
of `D₁`, its kernel inherits a continuous projection from that of `D₁`, and strictness comes from
openness onto the range: `D₁` is open onto its range, the kernel of `D₁.coprod D₂` is the fibre
product of `D₁` and `l ↦ D₂ (-l)`, and open maps are stable under pullback. No completeness of the
spaces or of the scalar field is required.

## Main declarations

* `ContinuousLinearMap.parameterProj`: the projection to the parameter space of the kernel of a
  total linearization `D₁.coprod D₂`.
* `ContinuousLinearMap.exact_kerCoprodHom_parameterProj`,
  `ContinuousLinearMap.exact_parameterProj_parameterToCoker`, and
  `ContinuousLinearMap.exact_parameterToCoker_cokerCoprodHom`: the exact sequence above.
* `ContinuousLinearMap.cokerCoprodHom`: the surjection from the original cokernel to that
  of the total linearization, with kernel the image of `parameterToCoker`.
* `ContinuousLinearMap.index_coprod`: finite-dimensional domain extension increases the index
  by the dimension of the added variables.
* `ContinuousLinearMap.kerEquivKerParameterProj`: the kernel of the projection is `ker D₁`.
* `ContinuousLinearMap.kerCoprodEquivOfRightInverse`: when `D₂` has a continuous linear right
  inverse, the kernel of the total linearization is `E × ker D₂`.
* `ContinuousLinearMap.range_parameterProj`: its range is the preimage of `range D₁` under `D₂`.
* `ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective`: the total linearization
  is onto exactly when the parameter directions span the cokernel of `D₁`.
* `ContinuousLinearMap.exact_of_linearEquiv_ker_coprod`: for a surjective total linearization,
  the exact sequence `0 → ker D₁ → X → Λ → F ⧸ range D₁ → 0` read through an identification
  `X ≃ ker (D₁.coprod D₂)`, and its splitting when the middle map vanishes; its pieces, which need
  no surjectivity, are `ContinuousLinearMap.exact_symm_comp_kerCoprodHom_parameterProj_comp`,
  `ContinuousLinearMap.exact_parameterProj_comp_parameterToCoker`,
  `ContinuousLinearMap.surjective_symm_comp_kerCoprodHom_iff` and
  `ContinuousLinearMap.parameterToCoker_injective_iff`.
* `ContinuousLinearMap.parameterProj_eq_zero_iff`, `ContinuousLinearMap.kerCoprodHom_bijective_iff`
  and `ContinuousLinearMap.parameterToCoker_bijective_iff`: for exact stabilizers, injective with
  range meeting `range D₁` only in `0`, the projection vanishes and `ker D₁` is the kernel of the
  total linearization; if the range of `D₂` also complements `range D₁`, then `Λ` is the cokernel
  of `D₁`, through `ContinuousLinearMap.parameterToCokerEquiv`.
* `ContinuousLinearMap.quotientRangeParameterProjEquiv`: for a surjective total linearization, the
  cokernel of the projection is the cokernel of `D₁`.
* `ContinuousLinearMap.parameterProj_surjective_iff`: for a surjective total linearization, the
  projection is surjective exactly when `D₁` is.
* `ContinuousLinearMap.index_parameterProj`: for a surjective total linearization, the
  projection has the same index as `D₁`.
* `ContinuousLinearMap.surjective_of_surjective_coprod_of_finrank_eq_zero` and
  `ContinuousLinearMap.finrank_ker_coprod_of_finrank_eq_zero`: for a zero-dimensional `Λ`, `D₁` is
  onto when `D₁.coprod D₂` is, and the two kernels have the same dimension.
* `ContinuousLinearMap.finrank_ker_add_finrank_range_parameterProj` and
  `ContinuousLinearMap.finrank_range_parameterProj_add_finrank_quotient_range`: the dimension
  counts of the kernel of the total linearization and, when it is onto, of the parameters.
* `ContinuousLinearMap.isOpenMap_rangeFactorization_parameterProj`: the projection is open onto
  its range when `D₁` is.
* `ContinuousLinearMap.isFredholm_parameterProj`: when `E` has continuous addition and `Λ`
  continuous negation, if `D₁` is Fredholm then the projection is Fredholm.
* `ContinuousLinearMap.parameterToCoker_bijective_of_forall_eq_smul`: a crossing of a Fredholm
  operator `T` of index `0` whose kernel is spanned by one vector `w₀` is regular, that is
  `v ↦ [K v]` is a bijection `ker T → F ⧸ range T`, as soon as `K w₀ ∉ range T`.
* `ContinuousLinearMap.kerCoprodMap`, `ContinuousLinearMap.exact_kerCoprodMap` and
  `ContinuousLinearMap.surjective_mkQ_comp_parameterProj`: for `ι : Λ → Λ'` with `D₂' ∘ ι = D₂`,
  the short exact sequence `0 → ker (D₁.coprod D₂) → ker (D₁.coprod D₂') → Λ' ⧸ range ι → 0`
  when `ι` is injective and `D₁.coprod D₂` is onto.
* `ContinuousLinearMap.rightInverse_prodMap_comp_coprod`: for `κ : Λ → Λ'` with `D₂' ∘ κ = D₂`,
  a right inverse `Q` of `D₁.coprod D₂` gives the right inverse `(id × κ) ∘ Q` of `D₁.coprod D₂'`.
* `ContinuousLinearMap.surjective_coprod_prodMap` and
  `ContinuousLinearMap.kerCoprodProdMapEquiv`: the direct sum of two stabilized operators is the
  stabilization of the direct sum by the direct sum of the stabilizers, onto when both are, and
  its kernel is the product of the two stabilized kernels.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Appendices A.2–A.3.
-/

public section

namespace ContinuousLinearMap

open Module

section Topological

variable {𝕜 : Type*} [Ring 𝕜]
variable {E Λ F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
variable (D₁ : E →L[𝕜] F) (D₂ : Λ →L[𝕜] F)

/-- The **parameter projection** of the total linearization `D₁.coprod D₂ : E × Λ →L[𝕜] F`: the
restriction to its kernel of the projection `E × Λ →L[𝕜] Λ`.

The kernel of the total linearization is the candidate tangent space to the universal zero set of
a parametrized equation; under the nonlinear hypotheses making that zero set a manifold, it is
its tangent space. This map is then the linearization of the projection of that zero set to the
space of parameters. Every continuous linear map out of `E × Λ` is of the form `D₁.coprod D₂`,
by `ContinuousLinearMap.coprod_comp_inl_inr`, so the coproduct source is no restriction. -/
def parameterProj : (D₁.coprod D₂).ker →L[𝕜] Λ :=
  (snd 𝕜 E Λ).domRestrict (D₁.coprod D₂).ker

/-- The parameter projection reads off the parameter component of a candidate tangent vector. -/
@[simp]
theorem parameterProj_apply (v : (D₁.coprod D₂).ker) : parameterProj D₁ D₂ v = (v : E × Λ).2 :=
  (rfl)

/-- A pair lies in the kernel of the total linearization exactly when `D₁` carries its first
component to the effect of the negated parameter. -/
theorem mem_ker_coprod_iff (x : E) (l : Λ) :
    (x, l) ∈ (D₁.coprod D₂).ker ↔ D₁ x = D₂ (-l) := by
  rw [LinearMap.mem_ker, map_neg, eq_neg_iff_add_eq_zero]
  simp

/-! ### Exactness at the candidate tangent space: the kernel of the projection -/

/-- The embedding `x ↦ (x, 0)` of `ker D₁` into the kernel of the total linearization: the formal
tangent directions to the universal zero set along which the parameter does not move. -/
def kerCoprodHom : D₁.ker →L[𝕜] (D₁.coprod D₂).ker :=
  (inl 𝕜 E Λ).restrict fun _ hx => by simpa [LinearMap.mem_ker] using hx

/-- The embedding sends `x` to the pair `(x, 0)`. -/
@[simp]
theorem kerCoprodHom_apply (x : D₁.ker) : (kerCoprodHom D₁ D₂ x : E × Λ) = ((x : E), 0) :=
  (rfl)

/-- **The kernel of the parameter projection is the kernel of `D₁`**, embedded by `x ↦ (x, 0)`. -/
private def kerParameterProjInverse :
    (parameterProj D₁ D₂).ker →L[𝕜] D₁.ker :=
  ((fst 𝕜 E Λ).comp (D₁.coprod D₂).ker.subtypeL).restrict fun v hv => by
    have hl : (v : E × Λ).2 = 0 := by simpa [LinearMap.mem_ker] using hv
    simpa [LinearMap.mem_ker, hl] using v.property

private def kerCoprodHomToKer :
    D₁.ker →L[𝕜] (parameterProj D₁ D₂).ker :=
  (kerCoprodHom D₁ D₂).codRestrict _ fun x => by simp [LinearMap.mem_ker]

/-- The continuous linear identification of `ker D₁` with the kernel of the projection. -/
def kerEquivKerParameterProj :
    D₁.ker ≃L[𝕜] (parameterProj D₁ D₂).ker :=
  ContinuousLinearEquiv.ofContinuousLinearMap (kerCoprodHomToKer D₁ D₂)
    (kerParameterProjInverse D₁ D₂)
    (ContinuousLinearMap.ext fun v => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · simp [kerCoprodHomToKer, kerParameterProjInverse]
      · have hv : ((v : (D₁.coprod D₂).ker) : E × Λ).2 = 0 := by
          have hv' : parameterProj D₁ D₂ (v : (D₁.coprod D₂).ker) = 0 := v.property
          simpa only [parameterProj_apply] using hv'
        simpa [kerCoprodHomToKer, kerParameterProjInverse] using hv.symm)
    (ContinuousLinearMap.ext fun x => by ext; simp [kerCoprodHomToKer, kerParameterProjInverse])

/-- The inverse identification takes the first component of a vector in the projection kernel. -/
@[simp]
theorem kerEquivKerParameterProj_symm_apply (v : (parameterProj D₁ D₂).ker) :
    (((kerEquivKerParameterProj D₁ D₂).symm v : D₁.ker) : E) =
      ((v : (D₁.coprod D₂).ker) : E × Λ).1 := by
  simp [kerEquivKerParameterProj, kerParameterProjInverse]

/-! ### Exactness at the parameter space: the range of the projection -/

/-- The range of the parameter projection is the set of parameter directions whose infinitesimal
effect `D₂ l` on the equation can already be undone by moving the solution.

No hypothesis on `D₁` or on the total linearization is needed. -/
@[simp]
theorem range_parameterProj :
    (parameterProj D₁ D₂).range = D₁.range.comap (D₂ : Λ →ₗ[𝕜] F) := by
  ext l
  simp only [LinearMap.mem_range, Submodule.mem_comap, coe_coe,
    parameterProj_apply]
  constructor
  · rintro ⟨⟨⟨x, m⟩, hk⟩, rfl⟩
    exact ⟨-x, by rw [map_neg, (mem_ker_coprod_iff D₁ D₂ x m).1 hk, map_neg, neg_neg]⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨(-x, l), (mem_ker_coprod_iff D₁ D₂ _ _).2 (by rw [map_neg, map_neg, hx])⟩, rfl⟩

/-- The map `Λ → F ⧸ range D₁` induced by `D₂`: it measures how far the infinitesimal effect of a
parameter direction is from being achievable by moving the solution. -/
noncomputable def parameterToCoker : Λ →ₗ[𝕜] F ⧸ D₁.range :=
  D₁.range.mkQ ∘ₗ (D₂ : Λ →ₗ[𝕜] F)

omit [ContinuousAdd F] in
/-- The induced map sends a parameter direction to the class of its infinitesimal effect. -/
@[simp]
theorem parameterToCoker_apply (l : Λ) : parameterToCoker D₁ D₂ l = D₁.range.mkQ (D₂ l) :=
  (rfl)

/-- The kernel of the map induced by `D₂` is the range of the parameter projection: this is
`ContinuousLinearMap.range_parameterProj` read in the quotient. -/
@[simp]
theorem ker_parameterToCoker :
    LinearMap.ker (parameterToCoker D₁ D₂) = (parameterProj D₁ D₂).range := by
  rw [parameterToCoker, LinearMap.ker_comp, Submodule.ker_mkQ, range_parameterProj]

/-- **The total linearization is surjective exactly when the parameter directions span the
cokernel of `D₁`.**

This is the criterion transversality arguments verify in practice: one exhibits enough
perturbations of the equation to cover every obstruction to solving the linearized equation. -/
theorem parameterToCoker_surjective_iff_coprod_surjective :
    Function.Surjective (parameterToCoker D₁ D₂) ↔ Function.Surjective (D₁.coprod D₂) := by
  -- `LinearMap.range_eq_top` is stated for the coercion of `D₁.coprod D₂` to a plain linear map,
  -- whose `DFunLike` coercion is only definitionally the one in the goal, so `rw` cannot reach it
  -- on the right-hand side; a typed `have` bridges the two coercions once and for all.
  have hcoprod : Function.Surjective (D₁.coprod D₂) ↔ (D₁.coprod D₂).range = ⊤ :=
    (LinearMap.range_eq_top (f := (D₁.coprod D₂ : E × Λ →ₗ[𝕜] F))).symm
  rw [hcoprod, ← LinearMap.range_eq_top, parameterToCoker, LinearMap.range_comp,
    Submodule.map_mkQ_eq_top, range_coprod]

/-! ### The exact sequence read through an identification of the kernel -/

section KernelIdentification

variable {X : Type*} [AddCommMonoid X] [Module 𝕜 X]

end KernelIdentification

/-! ### Exact stabilizers -/

/-! ### Exactness at the original cokernel -/

/-! ### The cokernel of the projection -/

/-- The cokernel of the parameter projection is the range of the map from parameters into the
cokernel of `D₁`. -/
noncomputable def quotientRangeParameterProjEquivRange :
    (Λ ⧸ (parameterProj D₁ D₂).range) ≃ₗ[𝕜] LinearMap.range (parameterToCoker D₁ D₂) :=
  (Submodule.quotEquivOfEq _ _ (ker_parameterToCoker D₁ D₂).symm).trans
    (LinearMap.quotKerEquivRange (parameterToCoker D₁ D₂))

/-- **For a surjective total linearization, the cokernel of the parameter projection is the
cokernel of `D₁`**, identified by the map induced by `D₂`.

`ContinuousLinearMap.ker_parameterToCoker` identifies the kernel of the map from parameters to the
cokernel with `range (parameterProj D₁ D₂)`, making the descended map on the quotient injective.
Surjectivity of the total linearization is what makes that descended map onto. -/
noncomputable def quotientRangeParameterProjEquiv (hD : Function.Surjective (D₁.coprod D₂)) :
    (Λ ⧸ (parameterProj D₁ D₂).range) ≃ₗ[𝕜] F ⧸ D₁.range :=
  (Submodule.quotEquivOfEq _ _ (ker_parameterToCoker D₁ D₂).symm).trans
    (LinearMap.quotKerEquivOfSurjective _
      ((parameterToCoker_surjective_iff_coprod_surjective D₁ D₂).mpr hD))

/-- If `D₁` is onto, then so is the parameter projection, with no hypothesis on the total
linearization. -/
theorem range_parameterProj_eq_top_of_range_eq_top (hD₁ : D₁.range = ⊤) :
    (parameterProj D₁ D₂).range = ⊤ := by
  rw [range_parameterProj, hD₁, Submodule.comap_top]

/-- Assuming the total linearization is surjective, the parameter projection is onto exactly when
`D₁` is. In the nonlinear application, this says that a parameter is a regular value of the
projection from the universal zero set precisely when the equation it indexes is regular. -/
theorem range_parameterProj_eq_top_iff (hD : (D₁.coprod D₂).range = ⊤) :
    (parameterProj D₁ D₂).range = ⊤ ↔ D₁.range = ⊤ := by
  rw [range_coprod] at hD
  refine ⟨fun h => ?_, range_parameterProj_eq_top_of_range_eq_top D₁ D₂⟩
  refine top_unique ?_
  rw [← hD]
  refine sup_le le_rfl ?_
  rintro _ ⟨l, rfl⟩
  have hl : l ∈ (parameterProj D₁ D₂).range := h.ge Submodule.mem_top
  rwa [range_parameterProj] at hl

/-- The `Function.Surjective` form of `ContinuousLinearMap.range_parameterProj_eq_top_iff`. -/
theorem parameterProj_surjective_iff (hD : Function.Surjective (D₁.coprod D₂)) :
    Function.Surjective (parameterProj D₁ D₂) ↔ Function.Surjective D₁ := by
  have h := range_parameterProj_eq_top_iff D₁ D₂ (LinearMap.range_eq_top.mpr hD)
  rw [LinearMap.range_eq_top, LinearMap.range_eq_top] at h
  exact h

/-! ### The dimensions of the kernel and cokernel -/

/-- The kernel of the parameter projection has the same dimension as the kernel of `D₁`. -/
@[simp]
theorem finrank_ker_parameterProj :
    finrank 𝕜 ((parameterProj D₁ D₂).ker) = finrank 𝕜 D₁.ker :=
  (kerEquivKerParameterProj D₁ D₂).toLinearEquiv.finrank_eq.symm

/-- For a surjective total linearization, the cokernel of the parameter projection has the same
dimension as the cokernel of `D₁`. -/
theorem finrank_quotient_range_parameterProj (hD : Function.Surjective (D₁.coprod D₂)) :
    finrank 𝕜 (Λ ⧸ (parameterProj D₁ D₂).range) = finrank 𝕜 (F ⧸ D₁.range) :=
  (quotientRangeParameterProjEquiv D₁ D₂ hD).finrank_eq

/-- **The parameter projection of a surjective total linearization has the same index as `D₁`.**

Under the hypotheses needed to apply `TauCeti.Analysis.Fredholm.LevelSet.Basic`, this equality
gives the dimension of the finite-dimensional model space for a regular fibre.

Neither operator is assumed Fredholm: both sides are differences of `Module.finrank`s, and the
exact sequence matches the four dimensions in pairs, junk values included. -/
theorem index_parameterProj (hD : Function.Surjective (D₁.coprod D₂)) :
    index (parameterProj D₁ D₂) = index D₁ := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub,
    finrank_ker_parameterProj, finrank_quotient_range_parameterProj D₁ D₂ hD]

end Topological

section ChangeOfParameters

/-! ### Changing the parameter space -/

variable {𝕜 : Type*} [Ring 𝕜]
variable {E Λ Λ' F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ]
variable [AddCommGroup Λ'] [Module 𝕜 Λ'] [TopologicalSpace Λ']
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
variable {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} {D₂' : Λ' →L[𝕜] F} {ι : Λ →ₗ[𝕜] Λ'}

end ChangeOfParameters

section DirectSum

/-! ### Direct sums of stabilized operators -/

variable {𝕜 : Type*} [Ring 𝕜]
variable {E Λ F E' Λ' F' : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
variable [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E']
variable [AddCommGroup Λ'] [Module 𝕜 Λ'] [TopologicalSpace Λ']
variable [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F'] [ContinuousAdd F']
variable {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} {D₁' : E' →L[𝕜] F'} {D₂' : Λ' →L[𝕜] F'}

end DirectSum

section SplitParameters

/-! ### Split parameter directions -/

variable {𝕜 : Type*} [Ring 𝕜]
variable {E Λ F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [IsTopologicalAddGroup Λ]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
variable (D₁ : E →L[𝕜] F) (D₂ : Λ →L[𝕜] F) {σ : F →L[𝕜] Λ}

end SplitParameters

section Dimension

variable {𝕜 : Type*} [DivisionRing 𝕜]
variable {E Λ F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
variable [ContinuousAdd F]
variable (D₁ : E →L[𝕜] F) (D₂ : Λ →L[𝕜] F)

/-- The kernel of the parameter projection is finite dimensional as soon as that of `D₁` is. -/
theorem finiteDimensional_ker_parameterProj [FiniteDimensional 𝕜 D₁.ker] :
    FiniteDimensional 𝕜 ((parameterProj D₁ D₂).ker) :=
  (kerEquivKerParameterProj D₁ D₂).toLinearEquiv.finiteDimensional

/-- The cokernel of the parameter projection is finite dimensional as soon as that of `D₁` is;
surjectivity of the total linearization is not needed. -/
theorem finiteDimensional_quotient_range_parameterProj
    [FiniteDimensional 𝕜 (F ⧸ D₁.range)] :
    FiniteDimensional 𝕜 (Λ ⧸ (parameterProj D₁ D₂).range) :=
  (quotientRangeParameterProjEquivRange D₁ D₂).symm.finiteDimensional

end Dimension

section OpenMap

variable {𝕜 : Type*} [Ring 𝕜]
variable {E Λ F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [ContinuousNeg Λ]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
variable (D₁ : E →L[𝕜] F) (D₂ : Λ →L[𝕜] F)

/-- The parameter projection of the kernel of `D₁.coprod D₂` is open onto its range as soon as
`D₁` is open onto its range: this kernel is the fibre product of `D₁` and `l ↦ D₂ (-l)`, and open
maps are stable under pullback (`Topology.IsInducing.isOpenMap_rangeFactorization_snd_comp`). -/
theorem isOpenMap_rangeFactorization_parameterProj
    (hopen : IsOpenMap (Set.rangeFactorization D₁)) :
    IsOpenMap (Set.rangeFactorization (parameterProj D₁ D₂)) := by
  have hproj : ⇑(parameterProj D₁ D₂) = Prod.snd ∘ Subtype.val :=
    funext (parameterProj_apply D₁ D₂)
  rw [hproj]
  refine Topology.IsInducing.subtypeVal.isOpenMap_rangeFactorization_snd_comp
    (g := fun l ↦ D₂ (-l)) ?_ hopen (by fun_prop)
  ext ⟨x, l⟩
  simpa only [Subtype.range_val_subtype, Set.mem_ofPred_eq, SetLike.mem_coe] using
    mem_ker_coprod_iff D₁ D₂ x l

end OpenMap

section Fredholm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E Λ F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [ContinuousNeg Λ]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
variable (D₁ : E →L[𝕜] F) (D₂ : Λ →L[𝕜] F)

/-- **The parameter projection is Fredholm** as soon as `D₁` is, when `E` has continuous addition,
`Λ` continuous negation and `F` continuous addition. When the total linearization is
surjective, `ContinuousLinearMap.index_parameterProj` also identifies their indices.

Applying Sard--Smale in the nonlinear setting is a further step requiring a suitable smooth chart,
real scalars, second countability, and the theorem's `C^k` threshold. -/
theorem isFredholm_parameterProj (hD₁ : IsFredholm D₁) :
    IsFredholm (parameterProj D₁ D₂) := by
  have hker := hD₁.finite_ker
  have hcoker := hD₁.finite_coker
  have hclosed : IsClosed ((parameterProj D₁ D₂).range : Set Λ) := by
    simpa only [range_parameterProj, Submodule.comap_coe, coe_coe] using
      hD₁.isClosed_range.preimage D₂.continuous
  refine ⟨?_, hclosed, finiteDimensional_ker_parameterProj D₁ D₂,
    finiteDimensional_quotient_range_parameterProj D₁ D₂, ?_⟩
  · -- Strictness: `D₁` is a quotient map onto its range, hence open onto it (`LinearMap.range D₁`
    -- has carrier `Set.range D₁`), and the projection inherits this by pullback.
    have hq : Topology.IsQuotientMap ((D₁ : E →ₗ[𝕜] F).rangeRestrict) := hD₁.isStrictMap
    have hopen : IsOpenMap (Set.rangeFactorization D₁) :=
      (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap hq).isOpenMap
    rw [Topology.isStrictMap_iff_isQuotientMap_rangeFactorization]
    exact IsOpenMap.isQuotientMap (isOpenMap_rangeFactorization_parameterProj D₁ D₂ hopen)
      (parameterProj D₁ D₂).continuous.rangeFactorization Set.rangeFactorization_surjective
  · obtain ⟨P, hP⟩ := hD₁.closedComplemented_ker
    refine ⟨(kerEquivKerParameterProj D₁ D₂).toContinuousLinearMap.comp
      (P.comp ((fst 𝕜 E Λ).comp (D₁.coprod D₂).ker.subtypeL)), ?_⟩
    intro v
    apply (kerEquivKerParameterProj D₁ D₂).symm.injective
    simpa using hP ((kerEquivKerParameterProj D₁ D₂).symm v)

end Fredholm

section Crossing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

end Crossing

end ContinuousLinearMap
