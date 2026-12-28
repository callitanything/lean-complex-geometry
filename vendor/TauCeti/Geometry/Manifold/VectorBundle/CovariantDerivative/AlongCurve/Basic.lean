/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/AlongCurve/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic

/-!
# A moving-chart formula for covariant differentiation along a curve

This file constructs a moving-chart candidate for the covariant derivative of a tangent field
along a curve.  At a parameter `t`, both the curve and the field are read in the tangent-bundle
trivialization coming from the chart centred at the current point `γ t`.  If `u` and `v` are those
coordinate readings and `Γ` is the Christoffel map of the connection in that frame, the defining
formula is

`D V / dt = v' + Γ(v, u')`.

The result is transported back to `TangentSpace I (γ t)`.  Thus the definition uses the chart at
the current point rather than a single global chart.  Derivatives are taken within a parameter
set `s`, so that the construction applies on a closed interval as well as on all of `𝕜`; the
unrestricted operator is the `s = Set.univ` case, exactly as Mathlib's `fderiv` is the
`Set.univ` case of `fderivWithin`.  This first part of the along-curve API proves the
characteristic additive and scalar Leibniz laws, locality in the field and parameter set, and
naturality under differentiable reparametrization.  For a field pulled back from an ambient vector
field, `AlongCurve/Pullback.lean` identifies the formula in an arbitrary fixed chart and with the
ambient covariant derivative.

## Main definitions and results

* `TauCeti.Manifold.sectionCoord`: the coordinate reading of a vector-bundle section along a map,
  specialized here to tangent fields along curves; see `VectorBundle/SectionAlongMap/Basic.lean`.
* `CovariantDerivative.alongCurveInChartWithin`: the model-space formula `v' + Γ(v, u')` within
  a parameter set, computed by `CovariantDerivative.alongCurveInChartWithin_apply`.
* `CovariantDerivative.alongCurveWithin`: the resulting tangent field along the curve, computed
  by `CovariantDerivative.alongCurveWithin_apply`, and its unrestricted case
  `CovariantDerivative.alongCurve`; `CovariantDerivative.alongCurveWithin_univ` relates them.
* `CovariantDerivative.alongCurveWithin_add`, `CovariantDerivative.alongCurveWithin_smul` and
  `CovariantDerivative.alongCurveWithin_const_smul`: additivity, the scalar Leibniz rule, and
  scalar homogeneity; each has an unrestricted counterpart.
* `CovariantDerivative.alongCurveWithin_zero`: the zero-field law, with
  `CovariantDerivative.alongCurve_zero` its unrestricted case.
* `CovariantDerivative.alongCurveWithin_sum` and `CovariantDerivative.alongCurve_sum`: additivity
  over finite sums of fields with differentiable coordinate readings.
* `CovariantDerivative.alongCurve_apply_apply`: the product rule for linear maps `Φ r`, such as a
  frame along the curve, applied to a moving vector `c r`: the covariant derivative of
  `r ↦ Φ r (c r)` is that of `r ↦ Φ r (c t)` plus `Φ t (c' t)`.
* `CovariantDerivative.alongCurveWithin_const`: along a constant curve the candidate is the
  ordinary derivative of the field, with `CovariantDerivative.alongCurve_const` its unrestricted
  case; `CovariantDerivative.alongCurveWithin_const_of_hasDerivWithinAt` and
  `CovariantDerivative.alongCurve_const_of_hasDerivAt` read off a known derivative, and
  `CovariantDerivative.alongCurve_const_const` is the case of a constant field.
* `CovariantDerivative.alongCurveWithin_inter`, `CovariantDerivative.alongCurveWithin_of_mem_nhds`,
  `CovariantDerivative.alongCurveWithin_subset`, `CovariantDerivative.alongCurveWithin_congr`, and
  `CovariantDerivative.alongCurveWithin_comp`: parameter-set and field locality and
  reparametrization, with
  `CovariantDerivative.alongCurve_congr` and `CovariantDerivative.alongCurve_comp` their
  unrestricted cases, and `CovariantDerivative.alongCurveWithin_congr_covariantDerivative` and
  `CovariantDerivative.alongCurve_congr_covariantDerivative` for congruence in the connection.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhauser, 1992, Ch. 2, Proposition 2.2.
* The moving-chart construction was informed by
  `formalized-sources/DoCarmo/DoCarmoLib/Riemannian/Connection/CovariantDerivativeAlong.lean` and
  `formalized-sources/DoCarmo/DoCarmoLib/Riemannian/Connection/AffineCovariantDerivativeAlong.lean`
  in the Apache-2.0
  [`frenzymath/Poincare-Conjecture`](https://github.com/frenzymath/Poincare-Conjecture) repository
  at revision `24f32e4d600878bfaac6bc2f2f9324175571c321`; this implementation instead uses Mathlib's
  `CovariantDerivative` and Tau Ceti's `christoffelMap` directly.
-/

public section

open Bundle Filter
open scoped Manifold Topology

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

variable (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (γ : 𝕜 → M) (V : ∀ t, TangentSpace I (γ t))

/-- The moving-chart coordinate formula for `V` along `γ` in the chart centred at `x`, taken
within the parameter set `s`: `v' + Γ(v, u')`, where `u = extChartAt I x ∘ γ` and
`v = sectionCoord 𝕜 γ V x` are the coordinate readings of the curve and the field, their
derivatives are taken within `s`, and `Γ` is the Christoffel map of `cov` in the local frame of
the fixed basis `Module.finBasis 𝕜 E`.  Its chart independence and agreement with an ambient
derivative are established for fields pulled back from ambient vector fields by
`CovariantDerivative.symmL_alongCurveInChartWithin_pullback`; they remain open here for a general
section along the curve.  When the coordinate readings are not differentiable within `s` at `t`,
`UniqueDiffWithinAt 𝕜 s t` fails,
or `γ` does not stay in `(trivializationAt E (TangentSpace I) x).baseSet` near `t` within `s`, its
components may carry their junk value `0`. -/
def alongCurveInChartWithin (s : Set 𝕜) (x : M) (t : 𝕜) : E :=
  derivWithin (sectionCoord 𝕜 (F := E) γ V x) s t +
    christoffelMap (Module.finBasis 𝕜 E)
      (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet)) (γ t)
        (sectionCoord 𝕜 (F := E) γ V x t) (derivWithin (extChartAt I x ∘ γ) s t)

/-- The defining formula for the coordinate covariant derivative within a parameter set. -/
theorem alongCurveInChartWithin_apply (s : Set 𝕜) (x : M) (t : 𝕜) :
    alongCurveInChartWithin cov γ V s x t =
      derivWithin (sectionCoord 𝕜 (F := E) γ V x) s t +
        christoffelMap (Module.finBasis 𝕜 E)
          (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet))
            (γ t) (sectionCoord 𝕜 (F := E) γ V x t) (derivWithin (extChartAt I x ∘ γ) s t) :=
  (rfl)

/-- The moving-chart candidate for the covariant derivative of `V` along `γ` within the parameter
set `s`, transported from the model space to `TangentSpace I (γ t)`.  Its identification with the
ambient covariant derivative is established for pulled-back fields by
`CovariantDerivative.alongCurveWithin_pullback`; it remains open here for a general section along
the curve.  It inherits the junk values of `alongCurveInChartWithin`.  The Christoffel map is read
in the local frame of the fixed basis `Module.finBasis 𝕜 E`. -/
def alongCurveWithin (s : Set 𝕜) (t : 𝕜) : TangentSpace I (γ t) :=
  (trivializationAt E (TangentSpace I) (γ t)).symmL 𝕜 (γ t)
    (alongCurveInChartWithin cov γ V s (γ t) t)

/-- The defining formula for the along-curve candidate within a parameter set: the coordinate
formula in the chart at the current point, transported back to the tangent space there. -/
theorem alongCurveWithin_apply (s : Set 𝕜) (t : 𝕜) :
    alongCurveWithin cov γ V s t =
      (trivializationAt E (TangentSpace I) (γ t)).symmL 𝕜 (γ t)
        (alongCurveInChartWithin cov γ V s (γ t) t) :=
  (rfl)

/-! ### Algebra laws -/

/-- The coordinate formula within a parameter set obeys the scalar Leibniz rule. -/
private theorem alongCurveInChartWithin_smul (f : 𝕜 → 𝕜) (s : Set 𝕜) (x : M) {t : 𝕜}
    (hf : DifferentiableWithinAt 𝕜 f s t)
    (hV : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V x) s t) :
    alongCurveInChartWithin cov γ (fun r ↦ f r • V r) s x t =
      derivWithin f s t • sectionCoord 𝕜 (F := E) γ V x t +
        f t • alongCurveInChartWithin cov γ V s x t := by
  rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply, sectionCoord_fun_smul,
    derivWithin_smul hf hV]
  simp only [Pi.smul_apply', map_smul, smul_add]
  abel

/-- The moving-chart candidate within a parameter set obeys the scalar Leibniz rule. -/
theorem alongCurveWithin_smul (f : 𝕜 → 𝕜) (s : Set 𝕜) {t : 𝕜}
    (hf : DifferentiableWithinAt 𝕜 f s t)
    (hV : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ t)) s t) :
    alongCurveWithin cov γ (fun r ↦ f r • V r) s t =
      derivWithin f s t • V t + f t • alongCurveWithin cov γ V s t := by
  rw [alongCurveWithin_apply, alongCurveWithin_apply,
    alongCurveInChartWithin_smul cov γ V f s (γ t) hf hV, map_add, map_smul, map_smul,
    sectionCoord_apply,
    (trivializationAt E (TangentSpace I) (γ t)).symmL_continuousLinearMapAt (R := 𝕜)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)) (V t)]

/-- The moving-chart candidate of the zero field within a parameter set is zero. -/
@[simp]
theorem alongCurveWithin_zero (s : Set 𝕜) (t : 𝕜) :
    alongCurveWithin cov γ (fun r : 𝕜 ↦ (0 : TangentSpace I (γ r))) s t = 0 := by
  rw [alongCurveWithin_apply, alongCurveInChartWithin_apply, sectionCoord_fun_zero (γ := γ)]
  simp only [derivWithin_zero, Pi.zero_apply, map_zero, zero_apply, add_zero]

/-! ### Constant curves -/

/-! ### Locality and reparametrization -/

variable {γ} in
/-- Covariant derivatives of sections along locally equal curves agree after identifying
their fibres. Values at the tested parameter are required as well as within-set germs. -/
theorem alongCurveWithin_congr_heq {δ : 𝕜 → M} {W : ∀ r, TangentSpace I (δ r)}
    {s : Set 𝕜} {t : 𝕜} (hγ : γ =ᶠ[𝓝[s] t] δ) (hγt : γ t = δ t)
    (hV : ∀ᶠ r in 𝓝[s] t, HEq (V r) (W r)) (hVt : HEq (V t) (W t)) :
    HEq (alongCurveWithin cov γ V s t) (alongCurveWithin cov δ W s t) := by
  have hread {x y : M} {v : TangentSpace I x} {w : TangentSpace I y}
      (hxy : x = y) (hvw : HEq v w) (z : M) :
      (trivializationAt E (TangentSpace I) z).continuousLinearMapAt 𝕜 x v =
        (trivializationAt E (TangentSpace I) z).continuousLinearMapAt 𝕜 y w := by
    subst y
    rw [eq_of_heq hvw]
  have hcoord (x : M) : sectionCoord 𝕜 (F := E) γ V x =ᶠ[𝓝[s] t]
      sectionCoord 𝕜 (F := E) δ W x := by
    filter_upwards [hγ, hV] with r hr hv
    simpa only [sectionCoord_apply] using hread hr hv x
  have hcoordt (x : M) : sectionCoord 𝕜 (F := E) γ V x t =
      sectionCoord 𝕜 (F := E) δ W x t := by
    simpa only [sectionCoord_apply] using hread hγt hVt x
  have hderiv (x : M) := (hcoord x).derivWithin_eq (hcoordt x)
  have hchart (x : M) := (hγ.fun_comp (extChartAt I x)).derivWithin_eq
    (congrArg (extChartAt I x) hγt)
  rw [alongCurveWithin_apply, alongCurveWithin_apply,
    alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
    hderiv, hcoordt, hchart]
  generalize γ t = x at *
  generalize δ t = y at *
  subst y
  rfl

/-- The moving-chart candidate within a parameter set depends only on the germ of the field along
that set, together with its value at the parameter under consideration. -/
theorem alongCurveWithin_congr {W : ∀ t, TangentSpace I (γ t)} {s : Set 𝕜} {t : 𝕜}
    (h : ∀ᶠ r in 𝓝[s] t, V r = W r) (ht : V t = W t) :
    alongCurveWithin cov γ V s t = alongCurveWithin cov γ W s t := by
  exact eq_of_heq (alongCurveWithin_congr_heq cov V Filter.EventuallyEq.rfl rfl
    (h.mono fun _ ↦ heq_of_eq) (heq_of_eq ht))

/-- The moving-chart candidate within a parameter set is natural under differentiable
reparametrization mapping that set into the parameter set of the original curve. The curve and the
field must both read differentiably at `φ t` in the chart centred at `γ (φ t)`. -/
theorem alongCurveWithin_comp (φ : 𝕜 → 𝕜) {s s' : Set 𝕜} {t : 𝕜}
    (hφ : DifferentiableWithinAt 𝕜 φ s' t) (hmaps : Set.MapsTo φ s' s)
    (hγ : DifferentiableWithinAt 𝕜 (extChartAt I (γ (φ t)) ∘ γ) s (φ t))
    (hV : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := E) γ V (γ (φ t))) s (φ t)) :
    alongCurveWithin cov (γ ∘ φ) (fun r ↦ V (φ r)) s' t =
      derivWithin φ s' t • alongCurveWithin cov γ V s (φ t) := by
  have hVcomp : derivWithin (sectionCoord 𝕜 (F := E) γ V (γ (φ t)) ∘ φ) s' t =
      derivWithin φ s' t • derivWithin (sectionCoord 𝕜 (F := E) γ V (γ (φ t))) s (φ t) :=
    derivWithin.scomp t hV hφ hmaps
  have hγcomp : derivWithin ((extChartAt I (γ (φ t)) ∘ γ) ∘ φ) s' t =
      derivWithin φ s' t • derivWithin (extChartAt I (γ (φ t)) ∘ γ) s (φ t) :=
    derivWithin.scomp t hγ hφ hmaps
  rw [alongCurveWithin_apply, alongCurveWithin_apply, alongCurveInChartWithin_apply,
    alongCurveInChartWithin_apply, sectionCoord_comp, ← Function.comp_assoc]
  simp only [Function.comp_apply]
  rw [hVcomp, hγcomp, map_smul, ← smul_add, map_smul]

/-! ### Finite sums -/

/-! ### Frames along a curve -/

end CovariantDerivative

section ConnectionCongr

open TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

namespace CovariantDerivative

end CovariantDerivative

end ConnectionCongr
