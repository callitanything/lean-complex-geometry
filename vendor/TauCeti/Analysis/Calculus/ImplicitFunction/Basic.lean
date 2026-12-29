/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/ImplicitFunction/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Smoothness of the complemented-kernel implicit function theorem

Let `f : E → F` be a map between Banach spaces which is strictly differentiable at `a` with
surjective derivative `f'` whose kernel is complemented. Mathlib's
`HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented` straightens `f` near `a`: it is
the homeomorphism `x ↦ (f x, P (x - a))` onto a neighbourhood of `(f a, 0)` in `F × ker f'`, where
`P` is the continuous projection onto `ker f'` chosen by the complementation hypothesis, and its
inverse restricted to the slice `{f a} × ker f'` is the implicit function of `f`.

Mathlib records the strict differentiability of that homeomorphism and of its inverse. This file
adds the `C^n` statements, obtained from Mathlib's smooth inverse theorem for an
`OpenPartialHomeomorph`, `OpenPartialHomeomorph.contDiffAt_symm`, and the value of the inverse
homeomorphism at `(f a, 0)`.

Smoothness of the inverse at a point of the target needs the derivative of the coordinate map to
be invertible there. At the base point that is the hypothesis of the theorem; away from it, it is
supplied by `TauCeti.Analysis.Calculus.InverseFunctionTheorem`, on the open neighbourhood
`HasStrictFDerivAt.implicitCoordSource` of the base point that the inverse function theorem itself
produced. So the implicit function is `C^n` on a whole neighbourhood of the origin of the slice,
not only at the origin: enough to compare two implicit-function charts smoothly, which is what a
manifold structure on a level set asks for.

Mathlib's `ImplicitFunctionData.contDiffAt_implicitFunction` is a `C^n` implicit function theorem
for the same data. It does not cover the complemented-kernel results below: it is stated over
`[RCLike 𝕜]` and assumes `n ≠ 0`,
whereas the results below hold over an arbitrary `[NontriviallyNormedField K]` — the generality in
which the underlying homeomorphism, and its consumer `TauCeti.levelSetChart`, are stated — and for
every `n : ℕ∞ω`. For product domains over `RCLike` scalars, this file strengthens Mathlib's
pointwise conclusion to smoothness on one open neighbourhood.

The implicit-function chart `Φ x = (f x, P (x - a))` also shows that a function `g` is locally a
function of `f` as soon as its derivative vanishes on the kernel of the derivative of `f`. Read
through `Φ`, such a `g` has zero derivative along each slice `{y} × ker f'`, so it is constant on
the convex pieces of those slices. Near `a` it is therefore `h ∘ f` with `h y = g (Φ⁻¹ (y, 0))`,
and `h` is as smooth as `f` and `g`.

## Main results

* `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction`: a `C^n` equation on an open set with
  invertible partial derivative has an implicit function which is `C^n` on one open neighbourhood.
* `ContDiffOn.exists_isOpen_contDiffOn_implicitParameter`: the case of a scalar unknown, solving
  `ℓ (H (λ, u)) = 0` for `λ` when `ℓ` is one on the derivative of `H` in the `λ` direction.
* `ContDiffAt.exists_contDiffAt_zero_continuation`: a zero of `f (p₀, ·)` with invertible
  derivative continues to a family of zeros of `f (p, ·)`, `C^n` at `p₀` and locally unique.
* `HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented_symm_self`: the inverse
  homeomorphism sends `(f a, 0)` back to the base point `a`.
* `HasStrictFDerivAt.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented`: the
  complemented-kernel implicit-function homeomorphism is as smooth as the equation, at every point
  where the equation is.
* `HasStrictFDerivAt.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm`: so is its
  inverse, at the image `(f a, 0)` of the base point.
* `HasStrictFDerivAt.eventually_implicitFunctionOfComplemented_eq`: near `0`, Mathlib's two
  spellings of the implicit function agree.
* `ContinuousLinearMap.implicitCoordEquiv`: the derivative `x ↦ (f' x, P x)` of the coordinate
  map, as a continuous linear equivalence; its inverse is the inclusion on `{0} × ker f'`
  (`ContinuousLinearMap.implicitCoordEquiv_symm_apply_zero_mk`).
* `ContinuousLinearMap.exists_isInvertible_prod_ker_of_surjective`: over `ℝ` or `ℂ`, for an onto
  operator `f` with finite-dimensional kernel there is a continuous linear map `q` to its kernel
  making the pair `(f, q)` invertible.
* `ContinuousLinearMap.linearCoord`: for a surjective linear map `A` between finite-dimensional
  real spaces, the coordinates `x ↦ (A x, P x)` with `P` a projection onto `ker A`
  (`ContinuousLinearMap.linearCoord_apply_fst`, `ContinuousLinearMap.linearCoord_coe`),
  and the linear section `ContinuousLinearMap.linearSection` of `A`, `y ↦ L⁻¹ (y, 0)`
  (`ContinuousLinearMap.apply_linearSection`, `ContinuousLinearMap.linearCoord_linearSection`).
  Every `x` is `s (A x) + P x` (`ContinuousLinearMap.linearSection_add_linearCoord_snd`).
* `HasStrictFDerivAt.implicitCoordSource`: an open neighbourhood of the base point on which the
  derivative of the coordinate map stays invertible.
* `HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented_congr` and
  `HasStrictFDerivAt.implicitCoordSource_congr`: both constructions depend only on the equation
  and the base point.
* `HasStrictFDerivAt.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem`: the
  inverse homeomorphism is `C^n` at every point of the target coming from that neighbourhood.
* `HasStrictFDerivAt.surjective_of_mem_implicitCoordSource`: the derivative of the equation stays
  surjective on that neighbourhood.
* `HasStrictFDerivAt.exists_isSliceChart_preimage_zero`: near a point where a `C^n` map has
  surjective derivative with complemented kernel, a `C^n` ambient chart flattens its zero set onto
  that kernel.
* `ContDiffAt.exists_eventuallyEq_comp_of_ker_fderiv_le`: near such a point, a `C^n` function
  whose derivative vanishes on the kernel of the derivative of `f` is `h ∘ f` for a function `h`
  which is `C^n` at `f a`.
* `ContDiffOn.exists_openPartialHomeomorph_eqOn_fderiv_comp`: the local normal form of a
  submersion. Near such a point a `C^n` map is its derivative composed with a `C^n` diffeomorphism
  `Θ x = L⁻¹ (f x, P (x - a))`, where `L = ContinuousLinearMap.implicitCoordEquiv`, so in suitable
  source coordinates a submersion is a surjective linear map.
* `ContDiffOn.exists_straightening_of_surjective_fderiv`: in finite dimensions, a `C¹` map with
  surjective derivative at `x₀` is `Dθ(x₀) ∘ Ψ` for a `C¹` map `Ψ` whose derivative is invertible
  near `x₀`.
* `ContDiffOn.exists_openPartialHomeomorph_apply_eq_of_linearIndependent`: in finite dimensions,
  a `C^m` map to `ℝ^S`, `m ≥ 1`, whose derivative components are linearly independent has its
  components among the coordinates of a `C^m` chart with values in `ℝⁿ`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace ContDiffOn

variable {𝕜 E₁ E₂ F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- A `C^n` equation on an open subset of a product whose derivative in the second variable is
invertible has an implicit function which is `C^n` on one open neighbourhood of the base parameter.

Mathlib proves smoothness at the base point. The local inverse used in that proof is smooth on its
whole open target, so restricting that target to the slice through the equation value gives a
single neighbourhood on which the implicit function is smooth. This distinction matters at
infinite regularity, where pointwise smoothness need not provide one neighbourhood valid for all
finite orders. -/
theorem exists_isOpen_contDiffOn_implicitFunction {u : E₁ × E₂} {f : E₁ × E₂ → F}
    {s : Set (E₁ × E₂)} {n : ℕ∞ω} (hf : ContDiffOn 𝕜 n f s) (hs : IsOpen s)
    (hu : u ∈ s) (hn : n ≠ 0)
    (hi : (fderiv 𝕜 f u ∘L ContinuousLinearMap.inr 𝕜 E₁ E₂).IsInvertible) :
    ∃ U : Set E₁, IsOpen U ∧ u.1 ∈ U ∧
      ContDiffOn 𝕜 n ((hf.contDiffAt (hs.mem_nhds hu)).implicitFunction hn hi) U := by
  let hfu : ContDiffAt 𝕜 n f u := hf.contDiffAt (hs.mem_nhds hu)
  let hstrict := hfu.hasStrictFDerivAt_fderiv hn
  let φ := hstrict.implicitFunctionDataOfProdDomain hi
  let e₀ := φ.hasStrictFDerivAt.toOpenPartialHomeomorph φ.prodFun
  let e := e₀.restrOpen s hs
  let U : Set E₁ := (fun x ↦ (f u, x)) ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hue : u ∈ e.source := by
    -- Restricting `e₀` to `s` replaces its source by `e₀.source ∩ s`.
    change u ∈ e₀.source ∩ s
    refine ⟨?_, hu⟩
    simpa only [e₀, φ, HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain] using
      φ.hasStrictFDerivAt.mem_toOpenPartialHomeomorph_source
  have huU : u.1 ∈ U := by
    -- Membership in `U` unfolds to membership of the corresponding slice point in `e.target`.
    change (f u, u.1) ∈ e.target
    simpa only [e, OpenPartialHomeomorph.coe_restrOpen, e₀, φ,
      HasStrictFDerivAt.toOpenPartialHomeomorph_coe, ImplicitFunctionData.prodFun_apply,
      HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain,
      HasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain] using e.map_source hue
  have hinv : ContDiffOn 𝕜 n e.symm e.target := by
    intro y hy
    have hxe : e.symm y ∈ e.source := e.map_target hy
    have hxe₀ : e.symm y ∈ e₀.source := hxe.1
    have hxS : e.symm y ∈ s := hxe.2
    have hy₀ : y ∈ e₀.target := by
      rw [← e.right_inv hy]
      exact e₀.map_source hxe₀
    have hprodAt : ContDiffAt 𝕜 n φ.prodFun (e₀.symm y) := by
      have hfAt : ContDiffAt 𝕜 n f (e₀.symm y) := by
        apply hf.contDiffAt (hs.mem_nhds ?_)
        simpa only [e, OpenPartialHomeomorph.coe_restrOpen_symm] using hxS
      convert hfAt.prodMk contDiffAt_fst using 1
      funext x
      simp only [ImplicitFunctionData.prodFun_apply, φ,
        HasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain,
        HasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain]
    have hiAt : ContDiffAt 𝕜 n e₀.symm y :=
      φ.hasStrictFDerivAt.contDiffAt_toOpenPartialHomeomorph_symm hy₀ hprodAt
    simpa only [e, OpenPartialHomeomorph.coe_restrOpen_symm] using hiAt.contDiffWithinAt
  refine ⟨U, hU, huU, ?_⟩
  have hcomp : ContDiffOn 𝕜 n (fun x ↦ (e.symm (f u, x)).2) U :=
    (hinv.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx ↦ hx).snd
  simpa only [hfu, hstrict, φ, e₀, e, U, ContDiffAt.implicitFunction_def,
    HasStrictFDerivAt.implicitFunctionOfProdDomain_def,
    ImplicitFunctionData.implicitFunction_def, Function.curry_apply,
    OpenPartialHomeomorph.coe_restrOpen_symm] using hcomp

end ContDiffOn

namespace ContDiffAt

variable {𝕜 E₁ E₂ F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

end ContDiffAt

namespace ContinuousLinearMap

variable {K E F : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F]

/-- The derivative at the base point of the implicit-function coordinate map
`x ↦ (f x, P (x - a))`, as a continuous linear equivalence `E ≃L[K] F × ker f'`: it is
`x ↦ (f' x, P x)`, where `P` is the projection onto `ker f'` chosen by the complementation
hypothesis. -/
noncomputable def implicitCoordEquiv (f' : E →L[K] F) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) : E ≃L[K] F × f'.ker :=
  f'.equivProdOfSurjectiveOfIsCompl (Classical.choose hker) hf'
    (LinearMap.range_eq_of_proj (Classical.choose_spec hker))
    (LinearMap.isCompl_of_proj (Classical.choose_spec hker))

@[simp]
theorem coe_implicitCoordEquiv (f' : E →L[K] F) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) :
    (f'.implicitCoordEquiv hf' hker : E →L[K] F × f'.ker) = f'.prod (Classical.choose hker) :=
  ContinuousLinearMap.ext fun x ↦ by
    simp [implicitCoordEquiv, ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl_apply]

/-- The equivalence `ContinuousLinearMap.implicitCoordEquiv` sends `v` to `(f' v, P v)`. -/
@[simp]
theorem implicitCoordEquiv_apply (f' : E →L[K] F) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) (v : E) :
    f'.implicitCoordEquiv hf' hker v = (f' v, Classical.choose hker v) := by
  rw [← ContinuousLinearEquiv.coe_coe, coe_implicitCoordEquiv, ContinuousLinearMap.prod_apply]

/-- A surjective map `f' : E → F` with complemented kernel, together with an identification `φ`
of its kernel with a model space `G`, gives a linear homeomorphism `G × F ≃ E` whose inverse has
the model coordinate of the chosen kernel projection as first component and `f'` itself as second
component. -/
theorem exists_continuousLinearEquiv_symm_eq {G : Type*} [NormedAddCommGroup G]
    [NormedSpace K G] (f' : E →L[K] F) (hf' : Function.Surjective f')
    (hker : f'.ker.ClosedComplemented) (φ : f'.ker ≃L[K] G) :
    ∃ A : (G × F) ≃L[K] E,
      (∀ x, (A.symm x).1 = φ (Classical.choose hker x)) ∧ ∀ x, (A.symm x).2 = f' x := by
  let L := f'.implicitCoordEquiv (LinearMap.range_eq_top.2 hf') hker
  let A : (G × F) ≃L[K] E :=
    ((φ.symm.prodCongr (ContinuousLinearEquiv.refl K F)).trans
      (ContinuousLinearEquiv.prodComm K _ _)).trans L.symm
  -- Inverting the product equivalences puts the kernel coordinate first.
  have hA_symm (x : E) : A.symm x = (φ (L x).2, (L x).1) := by
    simp only [A, ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodComm_symm,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.prodComm_apply,
      ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
      Prod.fst_swap, Prod.snd_swap]
  exact ⟨A, fun x ↦ by rw [hA_symm, implicitCoordEquiv_apply],
    fun x ↦ by rw [hA_symm, implicitCoordEquiv_apply]⟩

end ContinuousLinearMap

namespace ContinuousLinearMap

/-! ### Linear coordinates adapted to a surjective linear map -/

section LinearCoord

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  (A : E →L[ℝ] E') (hA : Function.Surjective A)

end LinearCoord

end ContinuousLinearMap

namespace HasStrictFDerivAt

variable {K E F : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F]
variable {f : E → F} {f' : E →L[K] F} {a : E}

/-- The complemented-kernel implicit-function homeomorphism is the coordinate map
`x ↦ (f x, P (x - a))`, as an equality of functions rather than pointwise. -/
private theorem coe_implicitToOpenPartialHomeomorphOfComplemented (hf : HasStrictFDerivAt f f' a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) :
    ⇑(hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker) =
      fun x ↦ (f x, Classical.choose hker (x - a)) :=
  funext (hf.implicitToOpenPartialHomeomorphOfComplemented_apply hf' hker)

/-- The inverse of Mathlib's complemented-kernel implicit-function homeomorphism sends the image
`(f a, 0)` of the base point back to the base point. -/
@[simp]
theorem implicitToOpenPartialHomeomorphOfComplemented_symm_self (hf : HasStrictFDerivAt f f' a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) :
    (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm (f a, 0) = a := by
  rw [← hf.implicitToOpenPartialHomeomorphOfComplemented_self hf' hker]
  exact (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).left_inv
    (hf.mem_implicitToOpenPartialHomeomorphOfComplemented_source hf' hker)

/-- Mathlib's complemented-kernel implicit-function homeomorphism is as smooth as the original map
at every point where the original map is smooth. -/
theorem contDiffAt_implicitToOpenPartialHomeomorphOfComplemented {n : ℕ∞ω} {x : E}
    (hf : HasStrictFDerivAt f f' a) (hcont : ContDiffAt K n f x)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) :
    ContDiffAt K n (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker) x := by
  rw [hf.coe_implicitToOpenPartialHomeomorphOfComplemented hf' hker]
  fun_prop

/-- The implicit-function coordinate map `x ↦ (f x, P (x - a))` is strictly differentiable at the
base point, with derivative the equivalence `ContinuousLinearMap.implicitCoordEquiv`. -/
theorem hasStrictFDerivAt_implicitCoord (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) :
    HasStrictFDerivAt (fun x ↦ (f x, Classical.choose hker (x - a)))
      (f'.implicitCoordEquiv hf' hker : E →L[K] F × f'.ker) a := by
  rw [ContinuousLinearMap.coe_implicitCoordEquiv]
  exact hf.prodMk ((Classical.choose hker).hasStrictFDerivAt.comp a
    ((hasStrictFDerivAt_id a).sub_const a))

/-- **The inverse of the implicit-function homeomorphism is `C^n` wherever the coordinate map has
invertible derivative.** Mathlib's `OpenPartialHomeomorph.contDiffAt_symm` asks for an invertible
derivative at the point one inverts around; `A` below is the derivative of the equation there, and
`(A, P)` is the derivative of the coordinate map. -/
theorem contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_isInvertible {n : ℕ∞ω}
    (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented)
    {y : F × f'.ker}
    (hy : y ∈ (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).target)
    {A : E →L[K] F}
    (hA : HasFDerivAt f A ((hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm y))
    (hAinv : (A.prod (Classical.choose hker)).IsInvertible)
    (hcont : ContDiffAt K n f
      ((hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm y)) :
    ContDiffAt K n (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm y := by
  obtain ⟨M, hM⟩ := hAinv
  refine (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).contDiffAt_symm
    (f₀' := M) hy ?_ (hf.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented hcont hf' hker)
  rw [hf.coe_implicitToOpenPartialHomeomorphOfComplemented hf' hker, hM]
  exact hA.prodMk ((Classical.choose hker).hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const a))

/-- The inverse of Mathlib's complemented-kernel implicit-function homeomorphism is as smooth as
the original map at the image of the base point. -/
theorem contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm {n : ℕ∞ω}
    (hf : HasStrictFDerivAt f f' a) (hcont : ContDiffAt K n f a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) :
    ContDiffAt K n
      (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm (f a, 0) := by
  have hbase := hf.implicitToOpenPartialHomeomorphOfComplemented_symm_self hf' hker
  refine hf.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_isInvertible hf' hker
    (hf.mem_implicitToOpenPartialHomeomorphOfComplemented_target hf' hker) (A := f') ?_ ?_ ?_
  · rw [hbase]; exact hf.hasFDerivAt
  · exact ⟨f'.implicitCoordEquiv hf' hker, ContinuousLinearMap.coe_implicitCoordEquiv ..⟩
  · rw [hbase]; exact hcont

/-! ### The neighbourhood on which the coordinate map stays invertible -/

/-- An open neighbourhood of the base point on which the derivative of the implicit-function
coordinate map `x ↦ (f x, P (x - a))` is still invertible: the source of the homeomorphism that
the inverse function theorem builds from that map. Like Mathlib's implicit-function homeomorphism
itself, it is a choice, and is described only through the lemmas below. -/
noncomputable def implicitCoordSource (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) : Set E :=
  ((hf.hasStrictFDerivAt_implicitCoord hf' hker).toOpenPartialHomeomorph
    fun x ↦ (f x, Classical.choose hker (x - a))).source

theorem isOpen_implicitCoordSource (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) : IsOpen (hf.implicitCoordSource hf' hker) :=
  OpenPartialHomeomorph.open_source _

theorem mem_implicitCoordSource (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (hker : f'.ker.ClosedComplemented) : a ∈ hf.implicitCoordSource hf' hker :=
  HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _

/-- **The derivative of the coordinate map stays invertible on
`HasStrictFDerivAt.implicitCoordSource`.** If `f` has derivative `A` at a point of that
neighbourhood, then `(A, P)` is a continuous linear equivalence, exactly as `(f', P)` is at the
base point. -/
theorem isInvertible_prod_of_mem_implicitCoordSource (hf : HasStrictFDerivAt f f' a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) {x : E}
    (hx : x ∈ hf.implicitCoordSource hf' hker) {A : E →L[K] F} (hA : HasFDerivAt f A x) :
    (A.prod (Classical.choose hker)).IsInvertible := by
  have : CompleteSpace f'.ker := hker.isClosed.completeSpace_coe
  exact (hf.hasStrictFDerivAt_implicitCoord hf'
    hker).isInvertible_of_mem_toOpenPartialHomeomorph_source hx
      (hA.prodMk ((Classical.choose hker).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)))

/-- **The derivative of the equation stays surjective on
`HasStrictFDerivAt.implicitCoordSource`.** The pair `(A, P)` is invertible there, and a pair is
invertible only if its first component is onto.

Surjectivity of the derivative is the hypothesis under which the level set of `f` is locally a
manifold, so this says that a regular point of a level set has a whole neighbourhood of regular
points, with no continuity argument on `x ↦ fderiv f x`. -/
theorem surjective_of_mem_implicitCoordSource (hf : HasStrictFDerivAt f f' a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) {x : E}
    (hx : x ∈ hf.implicitCoordSource hf' hker) {A : E →L[K] F} (hA : HasFDerivAt f A x) :
  Function.Surjective A := by
  intro x
  obtain ⟨y, hy⟩ := (Prod.fst_surjective.comp
    (hf.isInvertible_prod_of_mem_implicitCoordSource hf' hker hx hA).surjective) x
  exact ⟨y, by simpa using hy⟩

/-- **The implicit function is `C^n` on a whole neighbourhood of the origin of the slice.** The
inverse of the implicit-function homeomorphism is `C^n` at every point of its target whose
preimage lies in `HasStrictFDerivAt.implicitCoordSource`. -/
theorem contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_mem {n : ℕ∞ω}
    (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented)
    {y : F × f'.ker}
    (hy : y ∈ (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).target)
    (hmem : (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm y ∈
      hf.implicitCoordSource hf' hker)
    (hcont : ContDiffAt K n f
      ((hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm y)) :
    ContDiffAt K n (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm y := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact contDiffAt_zero.2 ⟨_, (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf'
      hker).open_target.mem_nhds hy, (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf'
      hker).continuousOn_symm⟩
  have hA := (hcont.differentiableAt hn).hasFDerivAt
  exact hf.contDiffAt_implicitToOpenPartialHomeomorphOfComplemented_symm_of_isInvertible hf' hker
    hy hA (hf.isInvertible_prod_of_mem_implicitCoordSource hf' hker hmem hA) hcont

/- Mathlib names the complemented-kernel implicit function twice, once as
`HasStrictFDerivAt.implicitFunctionOfComplemented` and once as the inverse of
`HasStrictFDerivAt.implicitToOpenPartialHomeomorphOfComplemented`. The two are equal by
definition, but neither definition is `@[expose]`d, so downstream they can only be identified
through Mathlib's own API, `HasStrictFDerivAt.eq_implicitFunctionOfComplemented`; that lemma is
itself eventual, which is why the statement below is too. -/

/-- Near `0`, the implicit function of `f` at the value `f a` agrees on the slice
`{f a} × ker f'` with the inverse of the complemented-kernel implicit-function homeomorphism. -/
theorem eventually_implicitFunctionOfComplemented_eq (hf : HasStrictFDerivAt f f' a)
    (hf' : f'.range = ⊤) (hker : f'.ker.ClosedComplemented) :
    ∀ᶠ k : f'.ker in 𝓝 0,
      hf.implicitFunctionOfComplemented f f' hf' hker (f a) k =
        (hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker).symm (f a, k) := by
  set e := hf.implicitToOpenPartialHomeomorphOfComplemented f f' hf' hker with he
  have htarget : (f a, (0 : f'.ker)) ∈ e.target :=
    hf.mem_implicitToOpenPartialHomeomorphOfComplemented_target hf' hker
  have hslice : ContinuousAt (fun k : f'.ker ↦ (f a, k)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hsymm : ContinuousAt (fun k : f'.ker ↦ e.symm (f a, k)) 0 :=
    (e.continuousAt_symm htarget).comp hslice
  have hmem : ∀ᶠ k : f'.ker in 𝓝 0, (f a, k) ∈ e.target :=
    hslice.preimage_mem_nhds (e.open_target.mem_nhds htarget)
  have himplicit :
      {x | hf.implicitFunctionOfComplemented f f' hf' hker (f x) (e x).snd = x} ∈
        𝓝 (e.symm (f a, 0)) := by
    rw [he, hf.implicitToOpenPartialHomeomorphOfComplemented_symm_self hf' hker]
    exact hf.eq_implicitFunctionOfComplemented hf' hker
  have hnear := hsymm.preimage_mem_nhds himplicit
  filter_upwards [hmem, hnear] with k hk hkey
  have hright := e.right_inv hk
  have hfst : f (e.symm (f a, k)) = f a :=
    (hf.implicitToOpenPartialHomeomorphOfComplemented_fst hf' hker _).symm.trans
      (congrArg Prod.fst hright)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hkey
  rw [hright, hfst] at hkey
  exact hkey

end HasStrictFDerivAt

/-! ### Functions constant along the level sets of a submersion -/

namespace ContDiffAt

open Metric

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : E → F} {g : E → G} {a : E} {n : ℕ∞ω}

end ContDiffAt

namespace ContDiffOn

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {n : ℕ∞ω} {f : E → F} {s : Set E} {a : E}

end ContDiffOn

namespace ContDiffOn

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

end ContDiffOn

namespace ContDiffOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Type*} [Fintype S] {n : ℕ} {m : ℕ∞ω}

end ContDiffOn

end
