/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Riemannian/Codifferential/Symbol.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic

/-!
# Commutators with functions and the principal symbol of `d*` and `Δ`

Multiplication by a smooth function `f` commutes with the exterior derivative `d` and the
codifferential `d*` up to zeroth-order terms:

`d (f α) = f dα + df ∧ α` and `d*(f β) = f d*β - ι_(grad f) β`

(`TauCeti.SmoothForm.codifferential_funSMulₗ`). Hence `d*` has order one (`[[d*, f], g] = 0`), and
the double commutator of the Hodge Laplacian `Δ = d*d + dd*` with `f` and `g` is
`[[Δ, f], g] = -2 ⟪df, dg⟫`, in particular `[[Δ, f], f] = -2 |df|²`. With the normalization
`σ(P)(df) = ½ [[P, f], f]` of the principal symbol of a second-order operator, this says that the
principal symbol of `Δ` at `df_x` is `-|df_x|² Id`, that is `|ξ|² Id` at `ξ = df_x` in the Fourier
convention `σ(∂ⱼ) = i ξⱼ`.

The zeroth-order operators in these commutators are the contraction `ι_(grad f)` with the gradient
(`TauCeti.SmoothForm.gradInteriorₗ`) and exterior multiplication `ε_(df) = df ∧ ·`
(`TauCeti.SmoothForm.extDerivWedgeₗ`). Both are linear over smooth functions, and they satisfy the
Koszul identity `df ∧ ι_(grad g) α + ι_(grad g) (df ∧ α) = ⟪grad g, grad f⟫ α`
(`TauCeti.SmoothForm.extDerivWedgeₗ_gradInteriorₗ_add_apply`). In particular the Laplacian of the
pair `(df ∧ ·, ι_(grad f))` is multiplication by `|df|²`
(`TauCeti.SmoothForm.laplacian_extDerivWedgeₗ_gradInteriorₗ_apply`), which supplies the potential
term of the Witten Laplacian.

## Main definitions

* `TauCeti.SmoothForm.gradInteriorₗ`: the contraction `ι_(grad f)` of smooth forms with the
  gradient of a smooth function.

## Main results

* `TauCeti.SmoothForm.coe_codifferential_funSMulₗ`, `TauCeti.SmoothForm.codifferential_funSMulₗ`:
  the Leibniz rule `d*(f β) = f d*β - ι_(grad f) β`.
* `TauCeti.SmoothForm.extDerivWedgeₗ_apply_eq_wedgeCovector`: exterior multiplication by `df` is
  pointwise exterior multiplication `TauCeti.wedgeCovector` by the gradient of `f`, evaluated on
  functions and one-forms in `TauCeti.SmoothForm.extDerivWedgeₗ_zero_apply` and
  `TauCeti.SmoothForm.extDerivWedgeₗ_one_apply`.
* `TauCeti.SmoothForm.codifferential_lie_lie_funSMulₗ_eq_zero`: `d*` has order one,
  `[[d*, f], g] = 0`.
* `TauCeti.SmoothForm.extDerivWedgeₗ_gradInteriorₗ_add_apply`,
  `TauCeti.SmoothForm.gradInteriorₗ_extDerivWedgeₗ_zero_apply`,
  `TauCeti.SmoothForm.extDerivWedgeₗ_gradInteriorₗ_apply_top`: the Koszul identity
  `df ∧ ι_(grad g) + ι_(grad g) (df ∧ ·) = ⟪grad g, grad f⟫`.
* `TauCeti.SmoothForm.laplacian_extDerivWedgeₗ_gradInteriorₗ_apply`: the Laplacian of the pair
  `(df ∧ ·, ι_(grad f))` is multiplication by `|df|²`.
* `TauCeti.SmoothForm.coe_lie_lie_hodgeLaplacian_funSMulₗ`,
  `TauCeti.SmoothForm.coe_lie_lie_hodgeLaplacian_funSMulₗ_self`: the principal symbol of the Hodge
  Laplacian, `[[Δ, f], g] = -2 ⟪df, dg⟫` and `[[Δ, f], f] = -2 |df|²`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothForm

section Commutator

variable [IsManifold I ∞ M] {k : ℕ}

/-- The double commutator `[[Q P, f], g]` of a composite of two operators whose commutators
`[P, h] = A h` and `[Q, h] = B h` with every smooth function `h` are fibrewise is
`(B g) (A f) + (B f) (A g)`. -/
private theorem lie_lie_comp_funSMulₗ_apply {j : ℕ}
    (P : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ j)
    (Q : SmoothForm I M ℝ j →ₗ[ℝ] SmoothForm I M ℝ k)
    (A : C^∞⟮I, M; ℝ⟯ → ∀ x : M,
      (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] TangentSpace I x [⋀^Fin j]→L[ℝ] ℝ)
    (B : C^∞⟮I, M; ℝ⟯ → ∀ x : M,
      (TangentSpace I x [⋀^Fin j]→L[ℝ] ℝ) →ₗ[ℝ] TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (hP : ∀ h α x, (P (funSMulₗ h α)).val x = h x • (P α).val x + A h x (α.val x))
    (hQ : ∀ h β x, (Q (funSMulₗ h β)).val x = h x • (Q β).val x + B h x (β.val x))
    (f g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k) (x : M) :
    (⁅⁅Q ∘ₗ P, funSMulₗ (F := ℝ) (k := k) f⁆, funSMulₗ g⁆ α).val x =
      B g x (A f x (α.val x)) + B f x (A g x (α.val x)) := by
  -- `P (f g α) = f P (g α) + g P (f α) - f g P α` as smooth forms.
  have hγ : P (funSMulₗ f (funSMulₗ g α)) =
      funSMulₗ f (P (funSMulₗ g α)) + funSMulₗ g (P (funSMulₗ f α)) -
        funSMulₗ f (funSMulₗ g (P α)) := by
    refine Subtype.ext (funext fun y ↦ ?_)
    simp only [hP, coe_funSMulₗ, map_smul, Submodule.coe_add, Submodule.coe_sub, Pi.add_apply,
      Pi.sub_apply]
    module
  simp only [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.comp_apply,
    map_sub, map_add, hγ, hQ, hP, map_smul, Submodule.coe_add, Submodule.coe_sub, coe_funSMulₗ,
    Pi.add_apply, Pi.sub_apply]
  module

end Commutator

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section GradOperators

variable {k : ℕ}

/-- Exterior multiplication `ε_u` by the gradient `u = grad f x` of `f` at `x` on alternating
forms of the tangent space, `TauCeti.wedgeCovector`. -/
private def gradWedge (f : M → ℝ) (j : ℕ) (x : M) :
    (TangentSpace I x [⋀^Fin j]→L[ℝ] ℝ) →ₗ[ℝ] TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℝ :=
  wedgeCovector (Manifold.mgradient I f x) j

/-- The contraction `ι_u` by the gradient `u = grad f x` of `f` at `x` on alternating forms of the
tangent space, the interior product `ContinuousAlternatingMap.curryLeftFlipL`. -/
private def gradContr (f : M → ℝ) (j : ℕ) (x : M) :
    (TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℝ) →ₗ[ℝ] TangentSpace I x [⋀^Fin j]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.curryLeftFlipL (𝕜 := ℝ) (F := ℝ) (n := j) (Manifold.mgradient I f x)

/-- The contraction by the gradient is the interior product with it. -/
private theorem gradContr_apply (f : M → ℝ) (j : ℕ) (β : RoughForm I M ℝ (j + 1)) (x : M) :
    gradContr f j x (β x) = RoughForm.interior (Manifold.mgradient I f) β x := by
  ext v
  simp [gradContr]

/-- `ι_v ε_u = ⟪v, u⟫` on functions, for the gradients `u` of `f` and `v` of `g`. -/
private theorem gradContr_gradWedge_zero (f g : M → ℝ) (x : M)
    (w : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ) :
    gradContr g 0 x (gradWedge f 0 x w) =
      ⟪Manifold.mgradient I g x, Manifold.mgradient I f x⟫ • w :=
  curryLeftFlipL_wedgeCovector_zero _ _ w

/-- The Koszul homotopy identity `ε_u ι_v + ι_v ε_u = ⟪v, u⟫` in positive degrees, for the
gradients `u` of `f` and `v` of `g`. -/
private theorem gradWedge_gradContr_add (f g : M → ℝ) (j : ℕ) (x : M)
    (w : TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℝ) :
    gradWedge f j x (gradContr g j x w) + gradContr g (j + 1) x (gradWedge f (j + 1) x w) =
      ⟪Manifold.mgradient I g x, Manifold.mgradient I f x⟫ • w :=
  (add_comm _ _).trans (curryLeftFlipL_wedgeCovector_add _ _ j w)

/-- Exterior multiplication by `df` is exterior multiplication by the gradient of `f`, read through
the identification of forms with the exterior algebra: `(df ∧ α)(x) = ε_(grad f x) (α(x))`. -/
theorem extDerivWedgeₗ_apply_eq_wedgeCovector (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k)
    (x : M) :
    (extDerivWedgeₗ f k α).val x = wedgeCovector (Manifold.mgradient I f x) k (α.val x) := by
  have hdf : mvfderiv I f x = innerSL ℝ (Manifold.mgradient I f x) := by
    ext w
    rw [innerSL_apply_apply, Manifold.inner_mgradient]
  ext v
  rw [extDerivWedgeₗ_apply, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    ← ContinuousAlternatingMap.wedge_def, mextDeriv_ofFunction, hdf]
  simp only [wedgeCovector_apply, alternatingFormEquiv_wedgeLeft_apply,
    LinearEquiv.apply_symm_apply]

/-- The Leibniz rule `d (f α) = f dα + df ∧ α` for smooth forms, with `df ∧ ·` written as exterior
multiplication by the gradient. -/
private theorem mextDerivₗ_funSMulₗ_eq_gradWedge (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k)
    (x : M) :
    (mextDerivₗ I k (funSMulₗ f α)).val x =
      f x • (mextDerivₗ I k α).val x + gradWedge f k x (α.val x) := by
  rw [mextDerivₗ_funSMulₗ, Submodule.coe_add, Pi.add_apply,
    extDerivWedgeₗ_apply_eq_wedgeCovector]
  simp only [coe_funSMulₗ]
  exact add_comm _ _

end GradOperators

section PrincipalSymbol

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

/-- **The Leibniz rule for the codifferential**: `d*(f β) = f d*β - ι_(grad f) β` for a smooth
function `f` and a smooth `(k + 1)`-form `β`. The commutator `[d*, f] = -ι_(grad f)` is a
zeroth-order operator, the principal symbol of `d*` at `df` up to the factor `i`. -/
theorem coe_codifferential_funSMulₗ (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (f : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ (k + 1)) :
    (codifferential o hkl (funSMulₗ f β) : RoughForm I M ℝ k) =
      (fun x ↦ f x • (codifferential o hkl β).val x) -
        RoughForm.interior (Manifold.mgradient I f) β.val := by
  have hlk : l + 1 + k = m := by omega
  funext x
  have hfin := o.fact_finrank_tangentSpace x
  rw [codifferential_apply o hkl hlk, hodgeStar_funSMulₗ, codifferential_apply o hkl hlk]
  simp only [SetLike.val_smul, coe_hodgeStar, Pi.smul_apply, RoughForm.hodgeStar_apply,
    mextDerivₗ_funSMulₗ_eq_gradWedge, map_add, map_smul, smul_add, Pi.sub_apply]
  rw [smul_comm, sub_eq_add_neg, ← gradContr_apply]
  congr 1
  -- `(-1) ^ (m (k + 2) + 1) ⋆ ε_u ⋆ = -ι_u` on `(k + 1)`-forms.
  exact (o.orientationAt x).neg_one_pow_smul_formHodgeStar_wedgeCovector_formHodgeStar _
    (hkl.trans hfin.out.symm) (hlk.trans hfin.out.symm) _

/-- `[d*, f] = -ι_(grad f)`, in the form consumed by the double commutator computation. -/
private theorem codifferential_funSMulₗ_apply (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (f : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ (k + 1)) (x : M) :
    (codifferential o hkl (funSMulₗ f β)).val x =
      f x • (codifferential o hkl β).val x + (-gradContr f k x) (β.val x) := by
  rw [congrFun (coe_codifferential_funSMulₗ o hkl f β) x, Pi.sub_apply, sub_eq_add_neg,
    LinearMap.neg_apply, gradContr_apply]

/-! ### Exterior multiplication by `df` and contraction with `grad f` -/

/-- **The principal symbol of the Hodge Laplacian**, polarized: for smooth functions `f` and `g`,
the double commutator of `Δ = d*d + dd*` with multiplication by `f` and `g` is multiplication by
`-2 ⟪grad f, grad g⟫`, `[[Δ, f], g] α = -2 ⟪df, dg⟫ α`. -/
theorem coe_lie_lie_hodgeLaplacian_funSMulₗ (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (f g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k) :
    (⁅⁅hodgeLaplacian o hkl, funSMulₗ (F := ℝ) (k := k) f⁆, funSMulₗ g⁆ α : RoughForm I M ℝ k) =
      fun x ↦ (-2 * ⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫) • α.val x := by
  funext x
  have hm := (o.fact_finrank_tangentSpace x).out
  have hgf := real_inner_comm (Manifold.mgradient I f x) (Manifold.mgradient I g x)
  rcases k with _ | k <;> rcases l with _ | l
  · -- On a zero-dimensional manifold both sides vanish.
    have : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.1 (hm.trans (by omega))
    have hL : hodgeLaplacian o hkl = 0 := LinearMap.ext (hodgeLaplacian_zero_zero o hkl)
    rw [hL, Subsingleton.elim (Manifold.mgradient I f x) 0]
    simp [Ring.lie_def]
  · -- On functions `Δ = d*d`, and `[[d*d, f], g] = -ι_v ε_u - ι_u ε_v = -2 ⟪u, v⟫`.
    have h : 0 + 1 + l = m := by omega
    rw [hodgeLaplacian_zero_add_one_eq_comp o hkl h,
      lie_lie_comp_funSMulₗ_apply _ _ (fun f ↦ gradWedge f 0) (fun f ↦ -gradContr f 0)
        (mextDerivₗ_funSMulₗ_eq_gradWedge ·) (codifferential_funSMulₗ_apply o h ·)]
    simp only [Pi.neg_apply, LinearMap.neg_apply, gradContr_gradWedge_zero, hgf]
    module
  · -- In the top degree `Δ = dd*`, and `[[dd*, f], g] = -ε_v ι_u - ε_u ι_v = -2 ⟪u, v⟫`, since
    -- exterior multiplication into degree `k + 2` vanishes.
    have hε (f g : C^∞⟮I, M; ℝ⟯) :
        gradWedge f k x (gradContr g k x (α.val x)) =
          ⟪Manifold.mgradient I g x, Manifold.mgradient I f x⟫ • α.val x := by
      rw [← gradWedge_gradContr_add f g k x (α.val x),
        (gradWedge f (k + 1) x (α.val x)).eq_zero_of_finrank_lt (by rw [Fintype.card_fin]; omega),
        map_zero, add_zero]
    rw [hodgeLaplacian_add_one_zero_eq_comp o hkl,
      lie_lie_comp_funSMulₗ_apply _ _ (fun f ↦ -gradContr f k) (fun f ↦ gradWedge f k)
        (codifferential_funSMulₗ_apply o hkl ·) (mextDerivₗ_funSMulₗ_eq_gradWedge ·)]
    simp only [Pi.neg_apply, LinearMap.neg_apply, map_neg, hε, hgf]
    module
  · -- In between, `[[Δ, f], g] = -(ι_v ε_u + ε_u ι_v) - (ι_u ε_v + ε_v ι_u) = -2 ⟪u, v⟫`.
    have h : k + 1 + 1 + l = m := by omega
    -- The ring commutator is additive in its first argument; `add_lie` would need the Lie ring
    -- structure of `Mathlib.Algebra.Lie.OfAssociative`, which is not imported here.
    have hadd (a b c d : Module.End ℝ (SmoothForm I M ℝ (k + 1))) :
        ⁅⁅a + b, c⁆, d⁆ = ⁅⁅a, c⁆, d⁆ + ⁅⁅b, c⁆, d⁆ := by
      simp only [Ring.lie_def, add_mul, mul_add, sub_mul, mul_sub]
      abel
    rw [hodgeLaplacian_add_one_add_one_eq_comp_add_comp o hkl h, hadd]
    simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
      lie_lie_comp_funSMulₗ_apply _ _ (fun f ↦ gradWedge f (k + 1)) (fun f ↦ -gradContr f (k + 1))
        (mextDerivₗ_funSMulₗ_eq_gradWedge ·) (codifferential_funSMulₗ_apply o h ·),
      lie_lie_comp_funSMulₗ_apply _ _ (fun f ↦ -gradContr f k) (fun f ↦ gradWedge f k)
        (codifferential_funSMulₗ_apply o hkl ·) (mextDerivₗ_funSMulₗ_eq_gradWedge ·),
      Pi.neg_apply, LinearMap.neg_apply, map_neg]
    linear_combination (norm := module) -gradWedge_gradContr_add f g k x (α.val x) -
      gradWedge_gradContr_add g f k x (α.val x) - hgf • α.val x

end PrincipalSymbol

end SmoothForm

end TauCeti
