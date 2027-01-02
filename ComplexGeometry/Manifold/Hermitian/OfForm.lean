module

public import ComplexGeometry.Manifold.Hermitian.Metric
public import ComplexGeometry.Manifold.Hermitian.TwoForm
public import ComplexGeometry.LineBundle.Curvature.Closedness
public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import TauCeti.Geometry.Manifold.Riemannian.Section
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Hermitian metrics from positive forms

A smooth real two-form `θ` with `θ(iv, iw) = θ(v, w)` and `θ(v, iv) > 0` for `v ≠ 0` is the
fundamental form of the Hermitian metric `g(v, w) = θ(v, iw)`. In particular a positive curvature
form of a holomorphic line bundle is the fundamental form of a Kähler metric.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.HermitianMetric
open Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

section OfForm

variable (θ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℝ 2)

/-- The bilinear form `θ(v, iw)` on a tangent space. -/
def formPairing (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  letI : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := (twoFormBilin (θ.val x : E [⋀^Fin 2]→L[ℝ] ℝ)).compl₂
    ((Complex.I • LinearMap.id : E →ₗ[ℂ] E).restrictScalars ℝ)
  (LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B) :
    E →L[ℝ] E →L[ℝ] ℝ)

theorem formPairing_apply (x : M) (v w : E) :
    formPairing θ x v w = θ.val x ![v, (Complex.I • w : E)] := rfl

theorem contMDiffAt_formPairing (x : M) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z →L[ℝ] ℝ) x
          (formPairing θ x)) x := by
  let : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  refine TauCeti.Manifold.contMDiffAt_bilinearField_of_apply₂ fun U W hU hW ↦ ?_
  have hJ : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y : M ↦ TotalSpace.mk' E y ((J₀).toEndomorphism y (W y))) x :=
    ((J₀).toEndomorphism.contMDiff x).clm_bundle_apply hW
  have h := (contMDiffAt_section_iff x).mp (TauCeti.SmoothBundleForm.contMDiffAt_eval₂ θ hU hJ)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  let F : E [⋀^Fin 2]→L[ℝ] ℝ := θ.val y
  let u : E := U y
  let w : E := W y
  refine Eq.trans ?_ (TauCeti.SmoothBundleForm.eval₂_apply θ y _ _).symm
  exact congrArg (fun t : E ↦ F ![u, t])
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply y w).symm

variable (hI : ∀ (x : M) (v w : E),
    θ.val x ![(Complex.I • v : E), (Complex.I • w : E)] = θ.val x ![v, w])
  (hpos : ∀ (x : M) (v : E), v ≠ 0 → 0 < θ.val x ![v, (Complex.I • v : E)])

include hI in
theorem formPairing_symm (x : M) (v w : E) : formPairing θ x v w = formPairing θ x w v := by
  let F : E [⋀^Fin 2]→L[ℝ] ℝ := θ.val x
  change F ![v, (Complex.I • w : E)] = F ![w, (Complex.I • v : E)]
  have h : F ![(Complex.I • v : E), (Complex.I • (Complex.I • w : E) : E)] =
      F ![v, (Complex.I • w : E)] := hI x v (Complex.I • w : E)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h
  have hn : F ![(Complex.I • v : E), -w] = -F ![(Complex.I • v : E), w] :=
    map_neg (twoFormBilin F (Complex.I • v : E)) w
  exact h.symm.trans (hn.trans (ContinuousAlternatingMap.apply_vecCons_swap F _ _).symm)

/-- The Riemannian metric `θ(v, iw)`. -/
def formMetric : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  letI : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    (⟨formPairing θ, contMDiffAt_formPairing θ⟩ : TauCeti.Manifold.BilinearSection 𝓘(ℝ, E) E
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) ℝ ∞)
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 (formPairing_symm θ hI), hpos⟩)

theorem formMetric_inner (x : M) (v w : E) :
    (formMetric θ hI hpos).inner x v w = θ.val x ![v, (Complex.I • w : E)] := by
  let : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  rw [formMetric, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner]
  rfl

/-- **The Hermitian metric of a positive form.** -/
def ofForm : HermitianMetric E M :=
  { formMetric θ hI hpos with
    inner_I := fun x v w ↦ by
      refine (formMetric_inner θ hI hpos x _ _).trans
        (Eq.trans ?_ (formMetric_inner θ hI hpos x v w).symm)
      exact hI x v (Complex.I • w : E) }

theorem ofForm_inner (x : M) (v w : E) :
    (ofForm θ hI hpos).inner x v w = θ.val x ![v, (Complex.I • w : E)] :=
  formMetric_inner θ hI hpos x v w

/-- The fundamental form of the metric of `θ` is `θ`. -/
theorem fundamentalForm_ofForm : (ofForm θ hI hpos).fundamentalForm = θ := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun t ↦ ?_)
  let v : E := t 0
  let w : E := t 1
  have ht : t = ![v, w] := by
    funext i
    fin_cases i <;> rfl
  rw [ht]
  exact ((ofForm θ hI hpos).fundamentalForm_apply x v w).trans
    ((ofForm_inner θ hI hpos x _ _).trans (hI x v w))

end OfForm

/-- **Kähler metrics from positive curvature.** If the curvature form of a metric on a holomorphic
line bundle is positive, then it is the fundamental form of a Kähler metric. -/
theorem exists_isKahler_of_weight [T2Space M] {ι : Type*} {L : LineCocycle E M ι}
    (a : SurfaceAnalysis.Curvature.Weight L)
    (hpos : ∀ (x : M) (v : E), v ≠ 0 → 0 < a.form.val x ![v, (Complex.I • v : E)]) :
    ∃ g : HermitianMetric E M, g.fundamentalForm = a.form ∧ g.IsKahler := by
  have hI (x : M) (v w : E) :
      a.form.val x ![(Complex.I • v : E), (Complex.I • w : E)] = a.form.val x ![v, w] :=
    a.invariant x v w
  refine ⟨ofForm a.form hI hpos, fundamentalForm_ofForm _ _ _, ?_⟩
  rw [IsKahler, fundamentalForm_ofForm]
  exact Subtype.ext ((TauCeti.mextDerivₗ_apply _ _ _).trans
    ((TauCeti.mem_closedForms _ _).mp a.closed))

end ComplexGeometry.HermitianMetric
