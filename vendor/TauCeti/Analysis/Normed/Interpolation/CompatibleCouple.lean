/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Interpolation/CompatibleCouple.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Normed.Module.Quotient

/-!
# Compatible couples of normed spaces

A *compatible couple* is a pair of normed spaces `X₀`, `X₁` together with continuous injective
linear maps into a common Hausdorff topological vector space `V`. It is the basic object of
interpolation theory: the intersection `X₀ ∩ X₁` and the sum `X₀ + X₁` are normed spaces, Banach
when `X₀` and `X₁` are, and the interpolation functors (the complex method and the real
`K`-method) produce spaces between them.

We realise both spaces without choosing a norm on `V`:

* the intersection `CompatibleCouple.inter` is the closed submodule of `X₀ × X₁` of pairs with
  equal images in `V`, normed by `max ‖x₀‖ ‖x₁‖`;
* the sum `CompatibleCouple.SumSpace` is the quotient of the `ℓ¹` product `WithLp 1 (X₀ × X₁)`
  by the closed kernel of `(x₀, x₁) ↦ x₀ + x₁`, so its norm is
  `‖u‖ = inf {‖x₀‖ + ‖x₁‖ | u = x₀ + x₁}`. It embeds injectively into `V` by
  `CompatibleCouple.sumSpaceEmbed`, with range `range embed₀ ⊔ range embed₁`.

## Main declarations

* `TauCeti.CompatibleCouple`: two continuous injective linear maps into a common space.
* `TauCeti.CompatibleCouple.inter`: the intersection, with its two norm-nonincreasing
  inclusions `interFst`, `interSnd`.
* `TauCeti.CompatibleCouple.tendsto_of_norm_le_rpow_mul_rpow`: for an additive map `T` out of the
  intersection with `‖T x‖ ≤ c ‖x‖_{X₀} ^ (1 - θ) ‖x‖_{X₁} ^ θ` and `0 ≤ θ < 1`, convergence in
  `X₀` with bounded errors in `X₁` gives convergence of the images.
* `TauCeti.CompatibleCouple.SumSpace`: the sum, with its norm-nonincreasing inclusions
  `fstToSum`, `sndToSum` and the injective map `sumSpaceEmbed` into `V`.
* `TauCeti.CompatibleCouple.toSum`: the factorisation through the sum space of a linear map into
  `V` whose values have bounded preimages in the sum.
* `TauCeti.CompatibleCouple.sumLift`: the extension to the sum of continuous linear maps on `X₀`
  and `X₁` that agree on the intersection.
* `TauCeti.CompatibleCouple.norm_sumSpace_lt_iff`, `TauCeti.CompatibleCouple.le_norm_sumSpace_iff`:
  the infimum description of the sum norm.
* `TauCeti.CompatibleCouple.refl`: the couple `(X, X)`, for which both norms are the norm of `X`.
* `TauCeti.CompatibleCouple.swap`, `TauCeti.CompatibleCouple.interSwap`,
  `TauCeti.CompatibleCouple.sumSwap`: reversal of the endpoints and the canonical isometric
  identifications of their intersection and sum spaces.
* `TauCeti.CompatibleCouple.smulSnd`: the couple with the norm of the second endpoint multiplied
  by `‖c‖`, for a unit `c` of the scalars.
* `TauCeti.CompatibleCouple.rescale`, `TauCeti.CompatibleCouple.rescaleSumEquiv`: the couple
  `(a X₀, b X₁)` with endpoint norms multiplied by `‖a‖` and `‖b‖`, and the identification of its
  sum space with that of `(X₀, X₁)`, sending `x₀ + x₁` to `a x₀ + b x₁`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §2.3 (Lemma 2.3.1).
-/

public noncomputable section

open WithLp

namespace TauCeti

/-- A compatible couple: two topological modules `X₀`, `X₁` with continuous injective linear maps
into a common topological module `V`. In interpolation theory `X₀`, `X₁` are normed (usually
Banach) spaces and `V` is a Hausdorff topological vector space; these hypotheses are imposed by
the constructions below rather than by the structure. -/
@[ext]
structure CompatibleCouple (𝕜 : Type*) [Semiring 𝕜] (X₀ X₁ V : Type*)
    [AddCommMonoid X₀] [Module 𝕜 X₀] [TopologicalSpace X₀]
    [AddCommMonoid X₁] [Module 𝕜 X₁] [TopologicalSpace X₁]
    [AddCommMonoid V] [Module 𝕜 V] [TopologicalSpace V] where
  /-- The embedding of the first space into the ambient space. -/
  embed₀ : X₀ →L[𝕜] V
  /-- The embedding of the second space into the ambient space. -/
  embed₁ : X₁ →L[𝕜] V
  embed₀_injective : Function.Injective embed₀
  embed₁_injective : Function.Injective embed₁

namespace CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V)

/-! ### The intersection -/

section Inter

/-- The intersection `X₀ ∩ X₁` of a compatible couple, realised as the submodule of `X₀ × X₁` of
pairs with the same image in the ambient space. With the product norm its norm is
`max ‖x₀‖ ‖x₁‖`. -/
def inter : Submodule 𝕜 (X₀ × X₁) :=
  LinearMap.eqLocus (C.embed₀.toLinearMap ∘ₗ LinearMap.fst 𝕜 X₀ X₁)
    (C.embed₁.toLinearMap ∘ₗ LinearMap.snd 𝕜 X₀ X₁)

@[simp]
theorem mem_inter_iff {x : X₀ × X₁} : x ∈ C.inter ↔ C.embed₀ x.1 = C.embed₁ x.2 :=
  Iff.rfl

/-- The inclusion of the intersection into the first space. -/
def interFst : C.inter →L[𝕜] X₀ :=
  (ContinuousLinearMap.fst 𝕜 X₀ X₁).comp C.inter.subtypeL

/-- The inclusion of the intersection into the second space. -/
def interSnd : C.inter →L[𝕜] X₁ :=
  (ContinuousLinearMap.snd 𝕜 X₀ X₁).comp C.inter.subtypeL

@[simp]
theorem interFst_apply (x : C.inter) : C.interFst x = (x : X₀ × X₁).1 :=
  (rfl)

@[simp]
theorem interSnd_apply (x : C.inter) : C.interSnd x = (x : X₀ × X₁).2 :=
  (rfl)

theorem embed₀_interFst (x : C.inter) : C.embed₀ (C.interFst x) = C.embed₁ (C.interSnd x) :=
  C.mem_inter_iff.1 x.property

theorem norm_interFst_le (x : C.inter) : ‖C.interFst x‖ ≤ ‖x‖ :=
  norm_fst_le (x : X₀ × X₁)

theorem norm_interSnd_le (x : C.inter) : ‖C.interSnd x‖ ≤ ‖x‖ :=
  norm_snd_le (x : X₀ × X₁)

end Inter

/-! ### The sum -/

section Sum

variable [ContinuousAdd V]

/-- The addition map `(x₀, x₁) ↦ x₀ + x₁` from the `ℓ¹` product to the ambient space. -/
def sumMap : WithLp 1 (X₀ × X₁) →L[𝕜] V :=
  C.embed₀.comp (WithLp.fstL 1 𝕜 X₀ X₁) + C.embed₁.comp (WithLp.sndL 1 𝕜 X₀ X₁)

@[simp]
theorem sumMap_apply (x : WithLp 1 (X₀ × X₁)) : C.sumMap x = C.embed₀ x.fst + C.embed₁ x.snd :=
  (rfl)

/-- The pairs `(x₀, x₁)` with `x₀ + x₁ = 0` in the ambient space. -/
def sumKer : Submodule 𝕜 (WithLp 1 (X₀ × X₁)) :=
  C.sumMap.ker

@[simp]
theorem mem_sumKer_iff {x : WithLp 1 (X₀ × X₁)} :
    x ∈ C.sumKer ↔ C.embed₀ x.fst + C.embed₁ x.snd = 0 :=
  Iff.rfl

instance [T1Space V] : IsClosed (C.sumKer : Set (WithLp 1 (X₀ × X₁))) :=
  C.sumMap.isClosed_ker

/-- The sum `X₀ + X₁` of a compatible couple: the quotient of the `ℓ¹` product of `X₀` and `X₁`
by the pairs adding to zero. Its norm is `‖u‖ = inf {‖x₀‖ + ‖x₁‖ | u = x₀ + x₁}`
(`norm_sumSpace_lt_iff`, `le_norm_sumSpace_iff`). It is a normed space when `V` is `T₁` (for
instance Hausdorff), and complete when `X₀` and `X₁` are. -/
abbrev SumSpace : Type _ :=
  WithLp 1 (X₀ × X₁) ⧸ C.sumKer

/-- The element `x₀ + x₁` of the sum space. -/
def sumMk : WithLp 1 (X₀ × X₁) →L[𝕜] C.SumSpace :=
  C.sumKer.mkQL

theorem sumMk_surjective : Function.Surjective C.sumMk :=
  C.sumKer.mkQ_surjective

theorem norm_sumMk_le (x : WithLp 1 (X₀ × X₁)) : ‖C.sumMk x‖ ≤ ‖x.fst‖ + ‖x.snd‖ :=
  (Submodule.Quotient.norm_mk_le _ x).trans_eq (prod_norm_eq_of_L1 x)

/-- The inclusion of the first space into the sum. -/
def fstToSum : X₀ →L[𝕜] C.SumSpace :=
  C.sumMk.comp ((WithLp.prodContinuousLinearEquiv 1 𝕜 X₀ X₁).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl 𝕜 X₀ X₁))

/-- The inclusion of the second space into the sum. -/
def sndToSum : X₁ →L[𝕜] C.SumSpace :=
  C.sumMk.comp ((WithLp.prodContinuousLinearEquiv 1 𝕜 X₀ X₁).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr 𝕜 X₀ X₁))

theorem fstToSum_add_sndToSum (x₀ : X₀) (x₁ : X₁) :
    C.fstToSum x₀ + C.sndToSum x₁ = C.sumMk (toLp 1 (x₀, x₁)) := by
  simp [fstToSum, sndToSum, ← map_add, ← toLp_add]

theorem sumMk_apply (x : WithLp 1 (X₀ × X₁)) :
    C.sumMk x = C.fstToSum x.fst + C.sndToSum x.snd := by
  rcases x with ⟨x₀, x₁⟩
  rw [toLp_fst, toLp_snd, fstToSum_add_sndToSum]

/-- Every element of the sum space is a sum `x₀ + x₁`. -/
theorem exists_fstToSum_add_sndToSum_eq (u : C.SumSpace) :
    ∃ x₀ x₁, C.fstToSum x₀ + C.sndToSum x₁ = u := by
  obtain ⟨x, rfl⟩ := C.sumMk_surjective u
  exact ⟨x.fst, x.snd, (C.sumMk_apply x).symm⟩

theorem norm_fstToSum_add_sndToSum_le (x₀ : X₀) (x₁ : X₁) :
    ‖C.fstToSum x₀ + C.sndToSum x₁‖ ≤ ‖x₀‖ + ‖x₁‖ := by
  simpa [fstToSum_add_sndToSum] using C.norm_sumMk_le (toLp 1 (x₀, x₁))

theorem norm_fstToSum_le (x : X₀) : ‖C.fstToSum x‖ ≤ ‖x‖ := by
  simpa using C.norm_fstToSum_add_sndToSum_le x 0

theorem norm_sndToSum_le (x : X₁) : ‖C.sndToSum x‖ ≤ ‖x‖ := by
  simpa using C.norm_fstToSum_add_sndToSum_le 0 x

/-- The injective map from the sum space to the ambient space, `x₀ + x₁ ↦ x₀ + x₁`. -/
def sumSpaceEmbed : C.SumSpace →L[𝕜] V :=
  C.sumKer.liftQL C.sumMap le_rfl

@[simp]
theorem sumSpaceEmbed_sumMk (x : WithLp 1 (X₀ × X₁)) :
    C.sumSpaceEmbed (C.sumMk x) = C.sumMap x :=
  (rfl)

@[simp]
theorem sumSpaceEmbed_fstToSum (x : X₀) : C.sumSpaceEmbed (C.fstToSum x) = C.embed₀ x := by
  simp [fstToSum]

@[simp]
theorem sumSpaceEmbed_sndToSum (x : X₁) : C.sumSpaceEmbed (C.sndToSum x) = C.embed₁ x := by
  simp [sndToSum]

theorem sumSpaceEmbed_injective : Function.Injective C.sumSpaceEmbed :=
  LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)

/-- Two elements of the sum space agree as soon as their images in the ambient space do. -/
theorem sumSpace_ext {u v : C.SumSpace} (h : C.sumSpaceEmbed u = C.sumSpaceEmbed v) : u = v :=
  C.sumSpaceEmbed_injective h

theorem fstToSum_injective : Function.Injective C.fstToSum := fun x y h =>
  C.embed₀_injective <| by simpa using congrArg C.sumSpaceEmbed h

theorem sndToSum_injective : Function.Injective C.sndToSum := fun x y h =>
  C.embed₁_injective <| by simpa using congrArg C.sumSpaceEmbed h

/-- The two routes from the intersection to the sum agree. -/
theorem fstToSum_interFst (x : C.inter) : C.fstToSum (C.interFst x) = C.sndToSum (C.interSnd x) :=
  C.sumSpace_ext <| by simpa using C.embed₀_interFst x

/-- Elements `x₀ ∈ X₀` and `x₁ ∈ X₁` have the same image in the sum exactly when they have the same
image in the ambient space, that is, when `(x₀, x₁)` lies in the intersection. -/
@[simp]
theorem fstToSum_eq_sndToSum_iff {x₀ : X₀} {x₁ : X₁} :
    C.fstToSum x₀ = C.sndToSum x₁ ↔ C.embed₀ x₀ = C.embed₁ x₁ :=
  ⟨fun h ↦ by simpa using congrArg C.sumSpaceEmbed h, fun h ↦ C.sumSpace_ext (by simpa using h)⟩

section ToSum

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A linear map `T : X → V` whose values `T x` are images of elements of the sum space of norm at
most `c ‖x‖` factors through the sum space: this is the continuous linear map `X → X₀ + X₁` sending
`x` to the unique `u` with `sumSpaceEmbed u = T x` (`sumSpaceEmbed_toSum`), of norm at most `c`
(`norm_toSum_le`). -/
def toSum (T : X →ₗ[𝕜] V) (c : ℝ) (hT : ∀ x, ∃ u, C.sumSpaceEmbed u = T x ∧ ‖u‖ ≤ c * ‖x‖) :
    X →L[𝕜] C.SumSpace :=
  LinearMap.mkContinuous
    { toFun x := (hT x).choose
      map_add' x y := C.sumSpace_ext <| (hT (x + y)).choose_spec.1.trans <| by
        simp only [map_add, (hT x).choose_spec.1, (hT y).choose_spec.1]
      map_smul' a x := C.sumSpace_ext <| (hT (a • x)).choose_spec.1.trans <| by
        simp only [RingHom.id_apply, map_smul, (hT x).choose_spec.1] }
    c fun x => (hT x).choose_spec.2

variable (T : X →ₗ[𝕜] V) (c : ℝ) (hT : ∀ x, ∃ u, C.sumSpaceEmbed u = T x ∧ ‖u‖ ≤ c * ‖x‖)

@[simp]
theorem sumSpaceEmbed_toSum (x : X) : C.sumSpaceEmbed (C.toSum T c hT x) = T x :=
  (hT x).choose_spec.1

theorem toSum_injective (hTi : Function.Injective T) : Function.Injective (C.toSum T c hT) :=
  fun x y h => hTi <| by rw [← sumSpaceEmbed_toSum C T c hT, h, sumSpaceEmbed_toSum]

end ToSum

section Lift

variable {W : Type*} [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]

/-- A continuous linear map out of the sum space is determined by its restrictions to `X₀` and
`X₁`. -/
@[ext]
theorem sumSpace_hom_ext {f g : C.SumSpace →L[𝕜] W} (h₀ : f.comp C.fstToSum = g.comp C.fstToSum)
    (h₁ : f.comp C.sndToSum = g.comp C.sndToSum) : f = g := by
  ext u
  obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u
  rw [map_add, map_add]
  exact congr_arg₂ (· + ·) (DFunLike.congr_fun h₀ x₀) (DFunLike.congr_fun h₁ x₁)

variable [ContinuousAdd W]

/-- The extension to the sum space of continuous linear maps `T₀ : X₀ →L W`, `T₁ : X₁ →L W` that
agree on the intersection: `x₀ + x₁ ↦ T₀ x₀ + T₁ x₁`. This is the universal property of the sum
(`sumLift_fstToSum`, `sumLift_sndToSum`, `sumLift_unique`). -/
def sumLift (T₀ : X₀ →L[𝕜] W) (T₁ : X₁ →L[𝕜] W)
    (h : ∀ x : C.inter, T₀ (C.interFst x) = T₁ (C.interSnd x)) : C.SumSpace →L[𝕜] W :=
  C.sumKer.liftQL (T₀.comp (WithLp.fstL 1 𝕜 X₀ X₁) + T₁.comp (WithLp.sndL 1 𝕜 X₀ X₁))
    fun x hx => by
      have hx' : C.embed₀ x.fst = C.embed₁ (-x.snd) := by
        rw [map_neg, eq_neg_iff_add_eq_zero]
        exact hx
      have := h ⟨(x.fst, -x.snd), hx'⟩
      simp only [interFst_apply, interSnd_apply, map_neg] at this
      simp [this]

variable (T₀ : X₀ →L[𝕜] W) (T₁ : X₁ →L[𝕜] W)
  (h : ∀ x : C.inter, T₀ (C.interFst x) = T₁ (C.interSnd x))

@[simp]
theorem sumLift_sumMk (x : WithLp 1 (X₀ × X₁)) :
    C.sumLift T₀ T₁ h (C.sumMk x) = T₀ x.fst + T₁ x.snd :=
  (rfl)

@[simp]
theorem sumLift_fstToSum (x : X₀) : C.sumLift T₀ T₁ h (C.fstToSum x) = T₀ x := by
  simp [fstToSum]

@[simp]
theorem sumLift_sndToSum (x : X₁) : C.sumLift T₀ T₁ h (C.sndToSum x) = T₁ x := by
  simp [sndToSum]

end Lift

section Morphism

variable {C} {Y₀ Y₁ W : Type*} [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [NormedAddCommGroup Y₁]
  [NormedSpace 𝕜 Y₁] [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [ContinuousAdd W]
  {D : CompatibleCouple 𝕜 Y₀ Y₁ W}

/-- A linear map `P` of sum spaces is a left inverse of another one `I` as soon as their
restrictions to the endpoints are left inverses of each other. -/
theorem leftInverse_of_leftInverse {I : C.SumSpace →ₗ[𝕜] D.SumSpace}
    {P : D.SumSpace →ₗ[𝕜] C.SumSpace} {I₀ : X₀ → Y₀} {I₁ : X₁ → Y₁} {P₀ : Y₀ → X₀}
    {P₁ : Y₁ → X₁} (hI₀ : ∀ x, I (C.fstToSum x) = D.fstToSum (I₀ x))
    (hI₁ : ∀ x, I (C.sndToSum x) = D.sndToSum (I₁ x))
    (hP₀ : ∀ y, P (D.fstToSum y) = C.fstToSum (P₀ y))
    (hP₁ : ∀ y, P (D.sndToSum y) = C.sndToSum (P₁ y)) (h₀ : Function.LeftInverse P₀ I₀)
    (h₁ : Function.LeftInverse P₁ I₁) : Function.LeftInverse P I := by
  intro u
  obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u
  rw [map_add, map_add, hI₀, hI₁, hP₀, hP₁, h₀, h₁]

/-- If `P₀`, `P₁` are left inverses of `I₀`, `I₁`, the map of sum spaces induced by `P₀`, `P₁`
is a left inverse of the one induced by `I₀`, `I₁`. -/
theorem leftInverse_sumLift (I₀ : X₀ →L[𝕜] Y₀) (I₁ : X₁ →L[𝕜] Y₁)
    (hI : ∀ x : C.inter, D.fstToSum (I₀ (C.interFst x)) = D.sndToSum (I₁ (C.interSnd x)))
    (P₀ : Y₀ →L[𝕜] X₀) (P₁ : Y₁ →L[𝕜] X₁)
    (hP : ∀ y : D.inter, C.fstToSum (P₀ (D.interFst y)) = C.sndToSum (P₁ (D.interSnd y)))
    (hPI₀ : Function.LeftInverse P₀ I₀) (hPI₁ : Function.LeftInverse P₁ I₁) :
    Function.LeftInverse (D.sumLift (C.fstToSum.comp P₀) (C.sndToSum.comp P₁) hP)
      (C.sumLift (D.fstToSum.comp I₀) (D.sndToSum.comp I₁) hI) :=
  leftInverse_of_leftInverse (I := (C.sumLift _ _ hI).toLinearMap)
    (P := (D.sumLift _ _ hP).toLinearMap) (fun x => C.sumLift_fstToSum _ _ hI x)
    (fun x => C.sumLift_sndToSum _ _ hI x) (fun y => D.sumLift_fstToSum _ _ hP y)
    (fun y => D.sumLift_sndToSum _ _ hP y) hPI₀ hPI₁

variable {e : C.SumSpace ≃ₗ[𝕜] D.SumSpace} {e₀ : X₀ ≃L[𝕜] Y₀} {e₁ : X₁ ≃L[𝕜] Y₁}

end Morphism

end Sum

/-! ### Reversing the endpoints -/

section SwapSum

variable [ContinuousAdd V] [T1Space V]

end SwapSum

/-! ### Rescaling the endpoints -/

section Rescale

variable {a b : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0)

section RescaleSum

variable [ContinuousAdd V]

end RescaleSum

end Rescale

/-! ### The diagonal couple -/

section Refl

variable (𝕜 X : Type*) [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The couple `(X, X)` with both embeddings the identity of `X`. -/
def refl : CompatibleCouple 𝕜 X X X where
  embed₀ := ContinuousLinearMap.id 𝕜 X
  embed₁ := ContinuousLinearMap.id 𝕜 X
  embed₀_injective := Function.injective_id
  embed₁_injective := Function.injective_id

@[simp]
theorem refl_embed₀ : (refl 𝕜 X).embed₀ = ContinuousLinearMap.id 𝕜 X :=
  (rfl)

@[simp]
theorem refl_embed₁ : (refl 𝕜 X).embed₁ = ContinuousLinearMap.id 𝕜 X :=
  (rfl)

variable {𝕜 X}

end Refl

/-! ### Rescaling the second endpoint -/

section SMulSnd

end SMulSnd

end CompatibleCouple

end TauCeti
