/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialForm/AlmostComplexType.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Analysis.Calculus.FDeriv.Equiv
public import TauCeti.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.LinearAlgebra.Complex.Conjugation
public import TauCeti.Topology.VectorBundle.Section

/-!
# The `(p,q)` type of complex-valued smooth forms on an almost complex manifold

Let `J` be a smooth almost complex structure on a manifold `M` and let `F` be a complex normed
space. This file decomposes the complex-valued smooth forms `SmoothForm I M F k` into their
components of type `(p,q)`, `p + q = k`, by applying the fibrewise type decomposition of
`TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType` in every tangent space.

A smooth endomorphism field `A` of the tangent bundle acts on complex-valued forms as the
derivation `ContMDiffSection.alternatingDerivation A`, which is
`ContinuousLinearMap.alternatingDerivation (A x)` in the fibre at `x`. In bundle coordinates this
derivation is a continuous bilinear expression in the coordinates of `A` and of the form, namely
Mathlib's derivative `ContinuousAlternatingMap.fderivCompContinuousLinearMap` of pullback at the
identity, so it preserves smoothness. A form has type `(p,q)` for `J`
(`TauCeti.SmoothForm.IsOfType`) when `p + q = k` and the derivation of `J` acts on it as
multiplication by `(p - q) * I`; equivalently, `p + q = k` and its value at every point has type
`(p,q)` for the almost complex structure of that tangent space. A one-form has type `(1,0)`
exactly when its complex-linear extension to the complexified tangent space vanishes on the vectors
of type `(0,1)` (the `-i`-eigenvectors of the complexification of `J`) at every point, and type
`(0,1)` exactly when it vanishes on the vectors of type `(1,0)`.

The type projections `TauCeti.SmoothAlmostComplexStructure.typeProjection J p q` are the fibrewise
type polynomials evaluated at the derivation of `J`. Hence they are complex-linear endomorphisms
of the space of smooth forms, given at every point by the fibrewise type projections. They are
complementary idempotents summing to the identity, whose ranges are the forms of each type.
They commute with complex-linear coefficient maps and with pullback along pseudoholomorphic smooth
maps, while conjugate-linear coefficient maps, such as complex conjugation of complex-valued
forms, exchange the types `(p,q)` and `(q,p)`.

The exterior derivative of a form of type `(p,q)` has components of the four types `(p+2,q-1)`,
`(p+1,q)`, `(p,q+1)` and `(p-1,q+2)` only. This is the pointwise statement
`ContinuousAlternatingMap.IsOfType.typeProjection_alternatizeUncurryFin_eq_zero` applied in charts,
and it holds at boundary and corner points as well.

## Main declarations

* `IsSmoothForm.alternatingDerivation`: the derivation along a `C^n` endomorphism field preserves
  `C^n` forms.
* `ContMDiffSection.alternatingDerivation`, `ContMDiffSection.realAlternatingDerivation`: the
  derivation of complex- and real-valued smooth forms along a smooth endomorphism field of the
  tangent bundle.
* `TauCeti.SmoothAlmostComplexStructure.covectorComplexStructure`: the dual almost complex structure
  on smooth real one-forms.
* `TauCeti.SmoothForm.IsOfType`: a smooth form has type `(p,q)`.
* `TauCeti.SmoothAlmostComplexStructure.typeProjection`: the projection onto smooth forms of type
  `(p,q)`.
* `TauCeti.SmoothAlmostComplexStructure.sum_typeProjection`,
  `TauCeti.SmoothAlmostComplexStructure.typeProjection_eq_of_sum_eq`: existence and uniqueness of
  the type decomposition.
* `TauCeti.SmoothAlmostComplexStructure.map_eq_of_forall_isOfType`: additive maps agreeing on the
  forms of each type agree.
* `TauCeti.SmoothForm.isOfType_one_zero_iff_eigenspace_le_ker`,
  `TauCeti.SmoothForm.isOfType_zero_one_iff_eigenspace_le_ker`: one-forms of type `(1,0)` and
  `(0,1)` through their complex-linear extensions to the complexified tangent spaces.
* `TauCeti.SmoothAlmostComplexStructure.mapCoeff_typeProjection_of_map_smul_conj`: conjugation.
* `TauCeti.SmoothAlmostComplexStructure.mpullback_typeProjection`: pullback along
  pseudoholomorphic maps.
* `TauCeti.SmoothAlmostComplexStructure.mpullbackType`: pullback along a pseudoholomorphic map as
  a complex-linear map between the forms of type `(p,q)`, with `mpullbackType_id` and
  `mpullbackType_comp`.
* `TauCeti.SmoothForm.IsOfType.alternatingDerivation_fderivWithin_inChartAt`: the derivative of
  the type equation in a chart.
* `TauCeti.SmoothForm.IsOfType.typeProjection_mextDerivₗ_eq_zero`,
  `TauCeti.SmoothForm.IsOfType.mextDerivₗ_eq_typeProjection_add`: the exterior derivative of a form
  of type `(p,q)` splits into its four bidegrees.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.2 and 2.6.
-/

public section

noncomputable section

open Bundle Polynomial
open scoped ContDiff Manifold Topology ComplexConjugate

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ}

namespace TauCeti

variable [IsManifold I 1 M]

/-- In the trivialization of the tangent bundle at `x₀`, the coordinates of the derivation of a
form along an endomorphism field are the derivative of pullback at the identity, applied to the
coordinates of the form in the direction of the coordinates of the endomorphism. -/
theorem inCoordinates_alternatingDerivation
    (A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x) (φ : RoughForm I M F k) (x₀ y : M)
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ContinuousAlternatingMap.inCoordinates E F x₀ y x₀ y ((A y).alternatingDerivation (φ y)) =
      (ContinuousAlternatingMap.inCoordinates E F x₀ y x₀ y (φ y)).fderivCompContinuousLinearMap
        (.id ℝ E) (ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
          x₀ y x₀ y (A y)) := by
  rw [← ContinuousLinearMap.alternatingDerivation_eq_fderivCompContinuousLinearMap]
  simp only [ContinuousAlternatingMap.inCoordinates]
  rw [← ContinuousLinearMap.alternatingDerivation_compContinuousAlternatingMap]
  refine (ContinuousLinearMap.alternatingDerivation_compContinuousLinearMap (fun w ↦ ?_) _).symm
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp, Function.comp_apply]
  exact (Trivialization.symmL_continuousLinearMapAt _ hy _).symm

/-- The derivation of a `C^n` form along a `C^n` endomorphism field of the tangent bundle is
`C^n`, within an arbitrary set. -/
theorem _root_.ContMDiffWithinAt.alternatingDerivation_form {n : WithTop ℕ∞} {s : Set M} {x : M}
    {A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x} {φ : RoughForm I M F k}
    (hA : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)) s x)
    (hφ : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s x) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y ((A y).alternatingDerivation (φ y))) s x := by
  rw [contMDiffWithinAt_hom_bundle] at hA
  rw [contMDiffWithinAt_continuousAlternatingMap_bundle] at hφ ⊢
  refine ⟨hφ.1, ?_⟩
  have h := ((ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM F
    (ContinuousLinearMap.id ℝ E) (ι := Fin k)).contDiff.comp_contMDiffWithinAt hφ.2).clm_apply hA.2
  have heq : (fun y ↦ ContinuousAlternatingMap.inCoordinates E F x y x y
      ((A y).alternatingDerivation (φ y))) =ᶠ[𝓝 x]
      (fun y ↦ (ContinuousAlternatingMap.inCoordinates E F x y x y
        (φ y)).fderivCompContinuousLinearMap (.id ℝ E)
          (ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
            x y x y (A y))) := by
    filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
    exact inCoordinates_alternatingDerivation A φ x y hy
  exact h.congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds

/-- The derivation of a `C^n` form along a `C^n` endomorphism field of the tangent bundle is a
`C^n` form. -/
theorem IsSmoothForm.alternatingDerivation {n : WithTop ℕ∞}
    {A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I n φ) :
    IsSmoothForm I n (fun y ↦ (A y).alternatingDerivation (φ y)) := by
  rw [isSmoothForm_def] at hφ ⊢
  exact fun y ↦ contMDiffWithinAt_univ.mp
    ((hA y).contMDiffWithinAt.alternatingDerivation_form (hφ y).contMDiffWithinAt)

end TauCeti

namespace ContMDiffSection

open TauCeti

variable [IsManifold I 1 M]

/-- A smooth endomorphism field `A` of the tangent bundle acts on complex-valued smooth forms as a
derivation, by `ContinuousLinearMap.alternatingDerivation` of `A x` in the fibre at each `x`. -/
def alternatingDerivation
    (A : ContMDiffSection I (E →L[ℝ] E) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) :
    Module.End ℂ (SmoothForm I M F k) where
  toFun φ := ⟨fun x ↦ (A x).alternatingDerivation (φ.val x),
    (φ.isSmoothForm.alternatingDerivation A.contMDiff).mem_smoothBundleForms⟩
  map_add' φ ψ := Subtype.ext <| funext fun x ↦ map_add _ (φ.val x) (ψ.val x)
  map_smul' c φ := Subtype.ext <| funext fun x ↦ map_smul _ c (φ.val x)

variable (A : ContMDiffSection I (E →L[ℝ] E) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)

/-- At every point, the derivation of smooth forms is the fibrewise derivation. -/
@[simp]
theorem coe_alternatingDerivation (φ : SmoothForm I M F k) :
    (A.alternatingDerivation φ).val = fun x ↦ (A x).alternatingDerivation (φ.val x) :=
  (rfl)

/-- Evaluation at a point intertwines every polynomial in the derivation of smooth forms with the
same polynomial in the fibrewise derivation. -/
theorem aeval_alternatingDerivation_apply (g : ℂ[X]) (φ : SmoothForm I M F k) (x : M) :
    (aeval A.alternatingDerivation g φ).val x = aeval (A x).alternatingDerivation g (φ.val x) := by
  let ev : SmoothForm I M F k →ₗ[ℂ] TangentSpace I x [⋀^Fin k]→L[ℝ] F :=
    { toFun φ := φ.val x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact (LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq (f := ev)
    (g := A.alternatingDerivation) (g₂ := (A x).alternatingDerivation) (LinearMap.ext
    fun φ ↦ rfl) g) φ).symm

/-- A smooth endomorphism field `A` of the tangent bundle acts on real-valued smooth `k`-forms as a
derivation, obtained by restricting `ContMDiffSection.alternatingDerivation` from complexified
forms. -/
def realAlternatingDerivation
    (A : ContMDiffSection I (E →L[ℝ] E) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) :
    Module.End ℝ (SmoothForm I M ℝ k) :=
  SmoothForm.mapCoeff Complex.reCLM ∘ₗ
    (A.alternatingDerivation (F := ℂ) (k := k)).restrictScalars ℝ ∘ₗ
      SmoothForm.mapCoeff Complex.ofRealCLM

/-- At every point, `realAlternatingDerivation` sums the form over replacing one tangent argument
by its image under `A`. -/
@[simp]
theorem realAlternatingDerivation_apply (φ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (A.realAlternatingDerivation φ).val x v =
      ∑ i, φ.val x (Function.update v i (A x (v i))) := by
  rw [realAlternatingDerivation, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    A.coe_alternatingDerivation, ContinuousLinearMap.alternatingDerivation_apply, map_sum]
  simp

end ContMDiffSection

namespace TauCeti

variable [IsManifold I ∞ M]

/-! ### Forms of type `(p,q)` -/

namespace SmoothForm

variable {φ ψ : SmoothForm I M F k} {J : SmoothAlmostComplexStructure I M} {p q : ℕ}

/-- A complex-valued smooth `k`-form `φ` has type `(p,q)` for a smooth almost complex structure
`J` when `p + q = k` and the derivation induced by `J` acts on `φ` as multiplication by
`(p - q) * I`. -/
def IsOfType (φ : SmoothForm I M F k) (J : SmoothAlmostComplexStructure I M) (p q : ℕ) : Prop :=
  p + q = k ∧ J.toEndomorphism.alternatingDerivation φ = (((p : ℂ) - q) * Complex.I) • φ

theorem isOfType_iff : φ.IsOfType J p q ↔
    p + q = k ∧ J.toEndomorphism.alternatingDerivation φ = (((p : ℂ) - q) * Complex.I) • φ :=
  Iff.rfl

/-- A smooth form has type `(p,q)` exactly when `p + q = k` and its value at every point has
type `(p,q)` for the almost complex structure of that tangent space. -/
theorem isOfType_iff_forall : φ.IsOfType J p q ↔
    p + q = k ∧ ∀ x, (φ.val x).IsOfType (J.toEndomorphism x) p q := by
  simp only [ContinuousAlternatingMap.isOfType_iff]
  refine ⟨fun h ↦ ⟨h.1, fun x ↦ ⟨h.1, congrArg (fun ψ : SmoothForm I M F k ↦ ψ.val x) h.2⟩⟩,
    fun h ↦ ⟨h.1, Subtype.ext <| funext fun x ↦ (h.2 x).2⟩⟩

theorem IsOfType.add_eq (h : φ.IsOfType J p q) : p + q = k :=
  h.1

/-- The value of a form of type `(p,q)` at a point has type `(p,q)`. -/
theorem IsOfType.apply (h : φ.IsOfType J p q) (x : M) :
    (φ.val x).IsOfType (J.toEndomorphism x) p q :=
  (isOfType_iff_forall.1 h).2 x

@[simp]
theorem isOfType_zero_iff : (0 : SmoothForm I M F k).IsOfType J p q ↔ p + q = k := by
  simp [isOfType_iff]

/-- Every complex-valued smooth function, as a `0`-form, has type `(0,0)`. -/
theorem isOfType_zero_zero (φ : SmoothForm I M F 0) (J : SmoothAlmostComplexStructure I M) :
    φ.IsOfType J 0 0 :=
  isOfType_iff_forall.2 ⟨rfl, fun x ↦ (φ.val x).isOfType_zero_zero _⟩

end SmoothForm

/-! ### The type projections -/

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M) {φ : SmoothForm I M F k} {p q p' q' : ℕ}

/-- The projection of complex-valued smooth `k`-forms onto the forms of type `(p,q)` for `J`. It
is the fibrewise type polynomial evaluated at the derivation induced by `J`, and it vanishes
unless `p + q = k`. -/
def typeProjection (p q : ℕ) : Module.End ℂ (SmoothForm I M F k) :=
  aeval J.toEndomorphism.alternatingDerivation (ContinuousLinearMap.typePolynomial k p q)

/-- At every point, the type projection of smooth forms is the fibrewise type projection. -/
@[simp]
theorem coe_typeProjection (p q : ℕ) (φ : SmoothForm I M F k) :
    (J.typeProjection p q φ).val = fun x ↦ (J.toEndomorphism x).typeProjection p q (φ.val x) := by
  funext x
  rw [typeProjection, ContMDiffSection.aeval_alternatingDerivation_apply,
    ContinuousLinearMap.typeProjection_eq_aeval]

end SmoothAlmostComplexStructure

namespace SmoothForm

open SmoothAlmostComplexStructure

variable {φ : SmoothForm I M F k} {J : SmoothAlmostComplexStructure I M} {p q p' q' : ℕ}

/-- The projection onto type `(p,q)` fixes the smooth forms of type `(p,q)`. -/
@[simp]
theorem IsOfType.typeProjection_self (h : φ.IsOfType J p q) : J.typeProjection p q φ = φ :=
  Subtype.ext <| funext fun x ↦ by simp [(h.apply x).typeProjection_self]

/-- The projection onto any other type annihilates the smooth forms of type `(p,q)`. -/
theorem IsOfType.typeProjection_of_ne (h : φ.IsOfType J p q) (hne : (p', q') ≠ (p, q)) :
    J.typeProjection p' q' φ = 0 :=
  Subtype.ext <| funext fun x ↦ by simp [(h.apply x).typeProjection_of_ne hne]

/-- For a form `φ` of type `(p,q)` and a family `f` vanishing at `0`, the sum over all types of `f`
applied to the type components of `φ` reduces to its `(p,q)` term. -/
theorem IsOfType.sum_typeProjection_eq {G : Type*} [AddCommMonoid G]
    (h : φ.IsOfType J p q) (f : ℕ × ℕ → SmoothForm I M F k → G)
    (hf : ∀ pq, f pq 0 = 0) :
    ∑ pq ∈ Finset.antidiagonal k, f pq (J.typeProjection pq.1 pq.2 φ) = f (p, q) φ := by
  rw [Finset.sum_eq_single (p, q), h.typeProjection_self]
  · intro pq _ hne
    rw [h.typeProjection_of_ne hne, hf]
  · intro hpq
    exact absurd (by simpa using h.add_eq) hpq

end SmoothForm

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

end SmoothAlmostComplexStructure

/-! ### Coefficient maps and pullback -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M) {p q : ℕ}

end SmoothAlmostComplexStructure

namespace SmoothForm

variable {φ : SmoothForm I M F k} {J : SmoothAlmostComplexStructure I M} {p q : ℕ}

end SmoothForm

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' M'} {u : M → M'}
  {p q : ℕ}

namespace SmoothAlmostComplexStructure

end SmoothAlmostComplexStructure

/-! ### The four bidegrees of the exterior derivative -/

namespace SmoothForm

variable {J : SmoothAlmostComplexStructure I M} {φ : SmoothForm I M F k} {p q P Q : ℕ}

end SmoothForm

namespace SmoothAlmostComplexStructure

/-- **The almost complex structure on smooth real one-forms** dual to a smooth almost complex
structure `J` on `M`, given by `(J.covectorComplexStructure a)_x(v) = -a_x(J_x v)`. -/
def covectorComplexStructure (J : SmoothAlmostComplexStructure I M) :
    AlmostComplexStructure (SmoothForm I M ℝ 1) where
  toLinearMap := -J.toEndomorphism.realAlternatingDerivation
  square_neg := by
    ext a x w
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.neg_apply, Submodule.coe_neg,
      Pi.neg_apply, _root_.neg_apply,
      ContMDiffSection.realAlternatingDerivation_apply, Fin.sum_univ_one]
    have hu1 : Function.update w 0 (J.toEndomorphism x (w 0)) = ![J x (w 0)] :=
      funext fun i ↦ by fin_cases i; rfl
    rw [hu1, Submodule.coe_neg, Pi.neg_apply, _root_.neg_apply, _root_.neg_neg,
      ContMDiffSection.realAlternatingDerivation_apply, Fin.sum_univ_one]
    have hu2 : Function.update ![J x (w 0)] 0 (J.toEndomorphism x (![J x (w 0)] 0)) =
        Function.update w 0 ((-1 : ℝ) • w 0) :=
      funext fun i ↦ by
        fin_cases i
        simp only [Fin.zero_eta, Function.update_self, Matrix.cons_val_zero, neg_one_smul]
        exact J.apply_apply x (w 0)
    rw [hu2, (a.val x).map_update_smul, Function.update_eq_self, neg_one_smul,
      LinearMap.neg_apply, LinearMap.id_apply, Submodule.coe_neg, Pi.neg_apply,
      _root_.neg_apply]

theorem covectorComplexStructure_apply (J : SmoothAlmostComplexStructure I M)
    (a : SmoothForm I M ℝ 1) :
    J.covectorComplexStructure a = -J.toEndomorphism.realAlternatingDerivation a :=
  (rfl)

@[simp]
theorem covectorComplexStructure_apply_vec (J : SmoothAlmostComplexStructure I M)
    (a : SmoothForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    (J.covectorComplexStructure a).val x ![v] = -a.val x ![J x v] := by
  rw [covectorComplexStructure_apply, Submodule.coe_neg, Pi.neg_apply,
    _root_.neg_apply, ContMDiffSection.realAlternatingDerivation_apply,
    Fin.sum_univ_one]
  congr 2
  exact funext fun i ↦ by fin_cases i; rfl

end SmoothAlmostComplexStructure

end TauCeti
