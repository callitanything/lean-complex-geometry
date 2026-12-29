/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/HodgeStar/AlternatingForm.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
public import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Algebra.Ring.NegOnePow

/-!
# The Hodge star of alternating forms

On an oriented finite-dimensional real inner product space `V` of dimension `m`, the Hodge star
of `⋀ᵏ V` is transported along `TauCeti.alternatingFormEquiv` to the continuous alternating forms
`V [⋀^Fin k]→L[ℝ] ℝ`, the fibres of the bundle of differential forms. This gives
`Orientation.formHodgeStar : (V [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ] V [⋀^Fin l]→L[ℝ] ℝ` for `k + l = m`.

It is characterized by the wedge identity `α ∧ ⋆β = ⟨α, β⟩ vol` of forms, where `∧` is the
wedge product of forms `ContinuousAlternatingMap.wedge`, `⟨·, ·⟩` is the Gram inner product
`TauCeti.alternatingFormInner` and `vol` is `Orientation.volumeForm`. This is the identity that
turns the `L²` pairing of forms on an oriented Riemannian manifold into an integral of a top
form. The star is an isometry, satisfies `⋆⋆ = (-1) ^ (k l)` on `k`-forms, and changes sign
with the orientation. In an even middle degree, such as two-forms in dimension four, it is a
self-adjoint involution whose `±1` eigenspaces are the self-dual and anti-self-dual forms; when
the degree is positive, each has half the dimension of the `k`-forms.

The star of the form dual to `u₁ ∧ ⋯ ∧ uₖ` is the volume form with `u₁, …, uₖ` inserted in its
first slots. In degree zero this says `⋆1 = vol` and `⋆vol = 1`; in degree one it says that the
star of the covector `⟪u, ·⟫` is the contraction `ι_u vol`.

In an arbitrary basis `b`, with dual basis `b*` for the inner product, the star is computed by
`(⋆α)(w) = ∑ α(b_{i₁}, …, b_{iₖ}) vol(b*_{i₁}, …, b*_{iₖ}, w₁, …, wₗ)`
(`Orientation.formHodgeStar_apply_eq_sum`). Writing `b*` through the inverse Gram matrix of `b`
(`Orientation.formHodgeStar_apply_eq_volumeForm_mul_sum`), in the coordinate frame of a Riemannian
metric this expresses the star through the inverse metric and the volume of the frame.

## Main definitions

* `Orientation.formHodgeStar`: the Hodge star of alternating forms.
* `Orientation.volumeFormContractionLinearIsometryEquiv`: contraction `v ↦ ι_v vol` as a
  linear isometric equivalence from vectors to codimension-one forms with the comass norm.

## Main results

* `Orientation.wedge_formHodgeStar_apply`: `α ∧ ⋆β = ⟨α, β⟩ vol`.
* `Orientation.formHodgeStar_wedge_formHodgeStar_apply_zero`: `⋆(α ∧ ⋆β) 0 = ⟨α, β⟩`.
* `Orientation.formHodgeStar_formHodgeStar`: `⋆⋆α = (-1) ^ (k l) α`.
* `Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply`: the star of the form dual to
  `u₁ ∧ ⋯ ∧ uₖ` evaluates on `(w₁, …, wₗ)` as `vol(u₁, …, uₖ, w₁, …, wₗ)`.
* `Orientation.formHodgeStar_constOfIsEmpty`, `Orientation.formHodgeStar_volumeFormL`:
  `⋆c = c vol` on constants and `⋆vol = 1`.
* `Orientation.alternatingFormInner_formHodgeStar`: the star preserves the inner product of forms.
* `Orientation.alternatingFormInner_formHodgeStar_left`: in an even middle degree the star is an
  involution and is self-adjoint.
* `Orientation.wedge_apply_orthonormalBasis`: in an even middle degree, the wedge of two forms on a
  positively oriented orthonormal basis is `⟨α, ⋆β⟩`, and
  `Orientation.wedge_apply_orthonormalBasis_eq_inner` reads it as `⟪y, ⋆x⟫` for the elements
  `x, y ∈ ⋀ᵏ V` representing `α` and `β`.
* `Orientation.two_mul_finrank_eigenspace_formHodgeStar_one`: in an even positive middle degree
  `k` of an `n`-dimensional space, the self-dual forms have dimension `n.choose k / 2`; likewise
  the anti-self-dual forms.
* `Orientation.formHodgeStar_apply_eq_sum`: the star in an arbitrary basis.
* `Orientation.formHodgeStar_apply_eq_volumeForm_mul_sum`: the star through the inverse Gram
  matrix of an arbitrary basis.
* `Orientation.curryLeftFlipL_eq_smul_formHodgeStar_wedgeCovector_formHodgeStar`: the interior
  product is `ι_u = (-1) ^ (n k) ⋆ ε_u ⋆` on `(k + 1)`-forms, and
  `Orientation.neg_one_pow_smul_formHodgeStar_wedgeCovector_formHodgeStar` absorbs the sign of
  the codifferential, `(-1) ^ (n (k + 2) + 1) ⋆ ε_u ⋆ = -ι_u`.
* `Orientation.wedgeCovector_formHodgeStar`: conversely `ε_u ⋆α = (-1) ^ k ⋆(ι_u α)` on
  `(k + 1)`-forms, and `Orientation.formHodgeStar_curryLeftFlipL`: `⋆(ι_u α) = (-1) ^ k ε_u ⋆α`.
* `Orientation.formHodgeStar_wedgeCovector`: `⋆(ε_u β) = (-1) ^ k ι_u ⋆β` on `k`-forms.
* `Orientation.formHodgeStar_wedgeCovector_curryLeftFlipL_sub`: `⋆[ε_u, ι_v] = -[ε_v, ι_u] ⋆`, and
  `Orientation.formHodgeStar_sum_sum_smul_wedgeCovector_curryLeft_sub`: the star anticommutes with
  `∑_{i,j} cᵢⱼ [ε_{eᵢ}, ι_{eⱼ}]` for a symmetric matrix `c`, the operators of Witten's frame
  formula.
* `Orientation.contDiffAt_formHodgeStar_comp`, `Orientation.contDiff_formHodgeStar_comp`,
  `Orientation.differentiableAt_formHodgeStar_comp`: applying the star pointwise preserves the
  regularity of differential forms.
* `Orientation.alternatingFormInner_wedge_curryLeft_add_formHodgeStar`: for a unit vector `T` of
  an oriented four-dimensional space, with covector `σ = ⟪T, ·⟫`, a two-form `F` satisfies
  `⟨σ ∧ ι_T F, F + ⋆F⟩ = |ι_T F|² + ⟨F, ⋆F⟩ / 2`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1.
-/

public section

noncomputable section

open Module exteriorPower TauCeti Set
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [_i : Fact (finrank ℝ V = n)]

namespace Orientation

variable (o : Orientation ℝ V (Fin n))

/-- The Hodge star of alternating forms on an oriented real inner product space, `k`-forms to
`l`-forms for `k + l = finrank ℝ V`: the Hodge star of `⋀ᵏ V` transported along
`TauCeti.alternatingFormEquiv`. It is characterized by `α ∧ ⋆β = ⟨α, β⟩ vol`
(`Orientation.wedge_formHodgeStar_apply`). -/
def formHodgeStar {k l : ℕ} (hkl : k + l = finrank ℝ V) :
    (V [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ] V [⋀^Fin l]→L[ℝ] ℝ :=
  ((alternatingFormEquiv V k).symm.trans (o.hodgeStar hkl)).trans (alternatingFormEquiv V l)

/-- The Hodge star of the form of `x ∈ ⋀ᵏ V` is the form of `⋆x`. -/
@[simp]
theorem formHodgeStar_alternatingFormEquiv {k l : ℕ} (hkl : k + l = finrank ℝ V)
    (x : ⋀[ℝ]^k V) :
    o.formHodgeStar hkl (alternatingFormEquiv V k x) =
      alternatingFormEquiv V l (o.hodgeStar hkl x) := by
  simp [formHodgeStar]

/-- Pullback along a linear isometric equivalence intertwines the Hodge stars for the
source orientation and its transported orientation. -/
theorem formHodgeStar_compContinuousLinearMap
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {k l : ℕ} [Fact (Module.finrank ℝ W = n)] (D : V ≃ₗᵢ[ℝ] W)
    (hV : k + l = Module.finrank ℝ V) (hW : k + l = Module.finrank ℝ W)
    (a : W [⋀^Fin k]→L[ℝ] ℝ) :
    ((Orientation.map (Fin n) D.toLinearEquiv o).formHodgeStar hW a).compContinuousLinearMap
        D.toLinearIsometry.toContinuousLinearMap =
      o.formHodgeStar hV (a.compContinuousLinearMap D.toLinearIsometry.toContinuousLinearMap) := by
  obtain ⟨u, rfl⟩ := ((alternatingFormEquiv W k).surjective.comp
    (exteriorPower.map_surjective (n := k) D.surjective)) a
  have hmusical (j : ℕ) (v : ⋀[ℝ]^j V) :
      (alternatingFormEquiv W j (exteriorPower.map j D.toLinearMap v)).compContinuousLinearMap
          D.toLinearIsometry.toContinuousLinearMap = alternatingFormEquiv V j v :=
    D.toLinearIsometry.alternatingFormEquiv_map v
  dsimp only [Function.comp_apply]
  rw [hmusical, Orientation.formHodgeStar_alternatingFormEquiv, o.hodgeStar_map D hV hW,
    hmusical, Orientation.formHodgeStar_alternatingFormEquiv]

/-- The Hodge star of a form `α` evaluates on `(v₁, …, vₗ)` as the volume of `a ∧ v₁ ∧ ⋯ ∧ vₗ`,
where `a ∈ ⋀ᵏ V` represents `α`. -/
theorem formHodgeStar_apply {k l : ℕ} (hkl : k + l = finrank ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin l → V) :
    o.formHodgeStar hkl α v =
      wedgePairing o.volumeEquiv hkl ((alternatingFormEquiv V k).symm α) (ιMulti ℝ l v) := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [formHodgeStar_alternatingFormEquiv, alternatingFormEquiv_apply, inner_hodgeStar_apply,
    LinearEquiv.symm_apply_apply]

/-- A top-degree inner product with a wedge of vectors, read in any degree `d = finrank ℝ V`: it
is the volume of the element times the volume form of the vectors. -/
private theorem inner_ιMulti_eq_volumeEquiv_mul_volumeForm {d : ℕ} (hd : d = finrank ℝ V)
    (z : ⋀[ℝ]^d V) (z' : ⋀[ℝ]^(finrank ℝ V) V) (hz : (z : ExteriorAlgebra ℝ V) = z')
    (v : Fin d → V) :
    ⟪z, ιMulti ℝ d v⟫ = o.volumeEquiv z' * o.volumeForm (v ∘ finCongr (hd.trans _i.out).symm) := by
  subst hd
  obtain rfl : z = z' := Subtype.ext hz
  rw [o.inner_eq_volumeEquiv_mul_volumeEquiv, volumeEquiv_ιMulti]

/-- **The wedge characterization of the Hodge star of forms**: for `k`-forms `α` and `β`,
`α ∧ ⋆β = ⟨α, β⟩ vol`, where `vol` is the volume form of the orientation, read in degree
`k + l = finrank ℝ V`. -/
theorem wedge_formHodgeStar_apply {k l : ℕ} (hkl : k + l = finrank ℝ V)
    (α β : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin (k + l) → V) :
    α.wedge (o.formHodgeStar hkl β) v =
      alternatingFormInner V k α β * o.volumeForm (v ∘ finCongr (hkl.trans _i.out).symm) := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V k).surjective α
  obtain ⟨b, rfl⟩ := (alternatingFormEquiv V k).surjective β
  -- The wedge of forms is the form of the exterior product `a ∧ ⋆b`, a top-degree element whose
  -- volume is `⟪a, b⟫`.
  set z : ⋀[ℝ]^(finrank ℝ V) V := ⟨_, by
    rw [← hkl]; exact (wedge ℝ V k l a (o.hodgeStar hkl b)).property⟩
  rw [formHodgeStar_alternatingFormEquiv, ← alternatingFormEquiv_wedge,
    alternatingFormEquiv_apply, alternatingFormInner_alternatingFormEquiv,
    ← o.wedgePairing_hodgeStar hkl, wedgePairing_apply_eq_of_coe_mul_eq _ hkl _ _ z rfl]
  exact o.inner_ιMulti_eq_volumeEquiv_mul_volumeForm hkl _ z rfl v

/-- **The square of the Hodge star of forms**: `⋆⋆α = (-1) ^ (k l) α` for a `k`-form `α`, where
`k + l = finrank ℝ V`. -/
theorem formHodgeStar_formHodgeStar {k l : ℕ} (hkl : k + l = finrank ℝ V)
    (hlk : l + k = finrank ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    o.formHodgeStar hlk (o.formHodgeStar hkl α) = (-1 : ℝ) ^ (k * l) • α := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [formHodgeStar_alternatingFormEquiv, formHodgeStar_alternatingFormEquiv,
    hodgeStar_hodgeStar, map_smul]

/-- Reversing the orientation negates the Hodge star of forms. -/
@[simp]
theorem formHodgeStar_neg_orientation {k l : ℕ} (hkl : k + l = finrank ℝ V)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) : (-o).formHodgeStar hkl α = -o.formHodgeStar hkl α := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V k).surjective α
  simp

/-! ### Wedges of vectors and the volume form -/

/-- **The Hodge star of a wedge of vectors**: the star of the form dual to `u₁ ∧ ⋯ ∧ uₖ`
evaluates on `(w₁, …, wₗ)` as the volume `vol(u₁, …, uₖ, w₁, …, wₗ)`. -/
theorem formHodgeStar_alternatingFormEquiv_ιMulti_apply {k l : ℕ} (hkl : k + l = finrank ℝ V)
    (u : Fin k → V) (w : Fin l → V) :
    o.formHodgeStar hkl (alternatingFormEquiv V k (ιMulti ℝ k u)) w =
      o.volumeForm (Fin.append u w ∘ Fin.cast (hkl.trans _i.out).symm) := by
  -- Re-indexing a wedge of vectors along a cast of `Fin` does not change it.
  have key : ∀ {N : ℕ} (h : N = k + l) (f : Fin (k + l) → V),
      ExteriorAlgebra.ιMulti ℝ N (f ∘ Fin.cast h) = ExteriorAlgebra.ιMulti ℝ (k + l) f := by
    rintro N rfl f
    rfl
  rw [o.formHodgeStar_apply, LinearEquiv.symm_apply_apply,
    wedgePairing_apply_eq_of_coe_mul_eq _ hkl _ _ (ιMulti ℝ _ (Fin.append u w ∘ Fin.cast hkl.symm))
      (by rw [ιMulti_apply_coe, ιMulti_apply_coe, ιMulti_apply_coe,
        ExteriorAlgebra.ιMulti_mul_ιMulti, key]),
    o.volumeEquiv_ιMulti]
  simp only [Function.comp_def, finCongr_apply, Fin.cast_cast]

/-- The Hodge star of a constant `c`, a form of degree zero, is `c vol`. -/
@[simp]
theorem formHodgeStar_constOfIsEmpty (hn : 0 + n = finrank ℝ V) (c : ℝ) :
    o.formHodgeStar hn (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c) =
      c • o.volumeFormL := by
  -- The constant `1` is the form dual to the empty wedge.
  have h1 : ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c =
      c • alternatingFormEquiv V 0 (ιMulti ℝ 0 Fin.elim0) := by
    ext v
    simp [inner_ιMulti_ιMulti]
  ext w
  rw [h1, map_smul, smul_apply,
    formHodgeStar_alternatingFormEquiv_ιMulti_apply, smul_apply,
    volumeFormL_apply, Fin.elim0_append]
  simp only [Function.comp_def, Fin.cast_cast, Fin.cast_eq_self]

/-- The Hodge star of the volume form is the constant `1`. -/
@[simp]
theorem formHodgeStar_volumeFormL (hn : n + 0 = finrank ℝ V) :
    o.formHodgeStar hn o.volumeFormL = ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1 := by
  rw [← one_smul ℝ o.volumeFormL, ← o.formHodgeStar_constOfIsEmpty (by omega),
    formHodgeStar_formHodgeStar, zero_mul, pow_zero, one_smul]

/-- **Recovering the inner product of `k`-forms via the Hodge star**: `⋆(α ∧ ⋆β)` evaluated at `0`
equals `⟨α, β⟩`. -/
theorem formHodgeStar_wedge_formHodgeStar_apply_zero {k l : ℕ} (hkl : k + l = finrank ℝ V)
    (hm0 : (k + l) + 0 = finrank ℝ V) (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    o.formHodgeStar hm0 (α.wedge (o.formHodgeStar hkl β)) 0 = alternatingFormInner V k α β := by
  obtain rfl : n = k + l := _i.out.symm.trans hkl.symm
  have hw : α.wedge (o.formHodgeStar hkl β) = alternatingFormInner V k α β • o.volumeFormL := by
    ext v
    simp [o.wedge_formHodgeStar_apply]
  rw [hw, map_smul, o.formHodgeStar_volumeFormL hm0]
  simp

/-! ### The even middle degree -/

/-- In a middle degree, the eigenspaces of the Hodge star of forms are those of the Hodge star of
`⋀ᵏ V`, read along `TauCeti.alternatingFormEquiv`. -/
theorem eigenspace_formHodgeStar {k : ℕ} (hkk : k + k = finrank ℝ V) (μ : ℝ) :
    Module.End.eigenspace (o.formHodgeStar hkk : Module.End ℝ (V [⋀^Fin k]→L[ℝ] ℝ)) μ =
      (Module.End.eigenspace (o.hodgeStar hkk : Module.End ℝ (⋀[ℝ]^k V)) μ).map
        (alternatingFormEquiv V k : ⋀[ℝ]^k V →ₗ[ℝ] V [⋀^Fin k]→L[ℝ] ℝ) := by
  ext α
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V k).surjective α
  simp only [Module.End.mem_eigenspace_iff, LinearEquiv.coe_toLinearMap,
    formHodgeStar_alternatingFormEquiv, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    ← map_smul, (alternatingFormEquiv V k).injective.eq_iff]

/-- In an even positive middle degree, the self-dual forms make up half of the `k`-forms: twice
the dimension of the `+1` eigenspace of the Hodge star of forms is `n.choose k`. For two-forms in
dimension four, the self-dual two-forms have dimension three. -/
theorem two_mul_finrank_eigenspace_formHodgeStar_one {k : ℕ} (hk : Even k) (hk₀ : 0 < k)
    (hkk : k + k = finrank ℝ V) :
    2 * finrank ℝ (Module.End.eigenspace
      (o.formHodgeStar hkk : Module.End ℝ (V [⋀^Fin k]→L[ℝ] ℝ)) 1) = n.choose k := by
  rw [eigenspace_formHodgeStar, LinearEquiv.finrank_map_eq,
    o.two_mul_finrank_eigenspace_hodgeStar_one hk hk₀ hkk]

/-- **The Hodge star of forms in an arbitrary basis**: if `b` is a basis of `V` and `b*` its dual
basis for the inner product, then `(⋆α)(w₁, …, wₗ)` is the sum over the increasing `k`-tuples
`i₁ < ⋯ < iₖ` of `α(b_{i₁}, …, b_{iₖ}) vol(b*_{i₁}, …, b*_{iₖ}, w₁, …, wₗ)`. -/
theorem formHodgeStar_apply_eq_sum {ι : Type*} [LinearOrder ι] [Fintype ι] {k l : ℕ}
    (hkl : k + l = finrank ℝ V) (b : Basis ι ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ) (w : Fin l → V) :
    o.formHodgeStar hkl α w = ∑ s : powersetCard ι k, α (b ∘ powersetCard.ofFinEmbEquiv.symm s) *
      o.volumeForm (Fin.append (LinearMap.BilinForm.dualBasis (innerₗ V) nondegenerate_inner b ∘
        powersetCard.ofFinEmbEquiv.symm s) w ∘ Fin.cast (hkl.trans _i.out).symm) := by
  -- Re-indexing a wedge of vectors along a cast of `Fin` does not change it.
  have key : ∀ {N : ℕ} (h : N = k + l) (f : Fin (k + l) → V),
      ExteriorAlgebra.ιMulti ℝ N (f ∘ Fin.cast h) = ExteriorAlgebra.ιMulti ℝ (k + l) f := by
    rintro N rfl f
    rfl
  rw [o.formHodgeStar_apply, b.alternatingFormEquiv_symm_eq_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, wedgePairing_apply_eq_of_coe_mul_eq _ hkl _ _
    (ιMulti ℝ _ (Fin.append (LinearMap.BilinForm.dualBasis (innerₗ V) nondegenerate_inner b ∘
      powersetCard.ofFinEmbEquiv.symm s) w ∘ Fin.cast hkl.symm))
    (by rw [ιMulti_apply_coe, ιMulti_apply_coe, ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_mul_ιMulti, key]), o.volumeEquiv_ιMulti]
  simp only [Function.comp_def, finCongr_apply, Fin.cast_cast]

/-- **The Hodge star of forms through the inverse Gram matrix**: for a basis `b` of `V` indexed by
`Fin n` with Gram matrix `G`, `(⋆α)(w)` is `vol(b)` times the sum over the increasing `k`-tuples
`i₁ < ⋯ < iₖ` of `α(b_{i₁}, …, b_{iₖ})` times the `b`-determinant of
`(∑ⱼ (G⁻¹)_{i₁ j} bⱼ, …, ∑ⱼ (G⁻¹)_{iₖ j} bⱼ, w₁, …, wₗ)`. -/
theorem formHodgeStar_apply_eq_volumeForm_mul_sum {k l : ℕ} (hkl : k + l = finrank ℝ V)
    (b : Basis (Fin n) ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ) (w : Fin l → V) :
    o.formHodgeStar hkl α w = o.volumeForm b * ∑ s : powersetCard (Fin n) k,
      α (b ∘ powersetCard.ofFinEmbEquiv.symm s) *
        b.det (Fin.append (fun i ↦ ∑ j,
          (Matrix.gram ℝ b)⁻¹ (powersetCard.ofFinEmbEquiv.symm s i) j • b j) w ∘
            Fin.cast (hkl.trans _i.out).symm) := by
  rw [o.formHodgeStar_apply_eq_sum hkl b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdual : LinearMap.BilinForm.dualBasis (innerₗ V) nondegenerate_inner b ∘
      powersetCard.ofFinEmbEquiv.symm s = fun i ↦ ∑ j,
        (Matrix.gram ℝ b)⁻¹ (powersetCard.ofFinEmbEquiv.symm s i) j • b j := by
    funext i
    exact b.dualBasis_innerₗ_eq_sum _
  have hvol : ∀ v, o.volumeForm v = o.volumeForm b * b.det v := fun v ↦ by
    conv_lhs => rw [AlternatingMap.eq_smul_basis_det b o.volumeForm]
    simp
  rw [hdual, hvol]
  ring

/-! ### The interior product through the star -/

section CurryLeftFlipL

open ContinuousAlternatingMap (curryLeftFlipL)

/-- **The interior product is conjugate to exterior multiplication by the star**: on
`(k + 1)`-forms, `ι_u = (-1) ^ (n k) ⋆ ε_u ⋆`, where `ι_u` is the interior product
`ContinuousAlternatingMap.curryLeftFlipL u` and `ε_u` is `TauCeti.wedgeCovector u`. This is
`Orientation.koszulDifferential_eq_smul_hodgeStar_wedgeLeft_hodgeStar` read on forms. -/
theorem curryLeftFlipL_eq_smul_formHodgeStar_wedgeCovector_formHodgeStar (u : V) {k l : ℕ}
    (hkl : k + 1 + l = finrank ℝ V) (hlk : l + 1 + k = finrank ℝ V)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    curryLeftFlipL (n := k) u α =
      (-1 : ℝ) ^ (n * k) • o.formHodgeStar hlk (wedgeCovector u l (o.formHodgeStar hkl α)) := by
  obtain ⟨a, rfl⟩ := (alternatingFormEquiv V (k + 1)).surjective α
  rw [curryLeftFlipL_alternatingFormEquiv, formHodgeStar_alternatingFormEquiv,
    wedgeCovector_alternatingFormEquiv, formHodgeStar_alternatingFormEquiv, ← map_smul,
    o.koszulDifferential_eq_smul_hodgeStar_wedgeLeft_hodgeStar u hkl hlk, _i.out]

/-- **The pointwise codifferential**: `(-1) ^ (n (k + 2) + 1) ⋆ ε_u ⋆ = -ι_u` on `(k + 1)`-forms,
with the sign of the codifferential `δ = (-1) ^ (n (k + 2) + 1) ⋆ d ⋆`. -/
theorem neg_one_pow_smul_formHodgeStar_wedgeCovector_formHodgeStar (u : V) {k l : ℕ}
    (hkl : k + 1 + l = finrank ℝ V) (hlk : l + 1 + k = finrank ℝ V)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (-1 : ℝ) ^ (n * (k + 2) + 1) •
        o.formHodgeStar hlk (wedgeCovector u l (o.formHodgeStar hkl α)) =
      -curryLeftFlipL (n := k) u α := by
  rw [o.curryLeftFlipL_eq_smul_formHodgeStar_wedgeCovector_formHodgeStar u hkl hlk, ← neg_smul]
  congr 1
  rw [pow_succ, mul_neg_one, show n * (k + 2) = n * k + 2 * n by ring, pow_add,
    Even.neg_one_pow ⟨n, two_mul n⟩, mul_one]

end CurryLeftFlipL

/-! ### Applying the star pointwise -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ}

end Pointwise

/-! ### Two-forms split along a unit vector -/

section VolumeFormContraction

open ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)] (o : Orientation ℝ E (Fin (k + 1)))

end VolumeFormContraction

end Orientation
