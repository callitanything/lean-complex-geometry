module

public import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormSubmodule
public import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
public import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormPoincare

/-!
# Closed covector fields and closed alternating forms in degree one

A covector field and the alternating form in one variable with the same
values represent the same class. No sign or factor is introduced.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealOneForm

open TauCeti

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {α : RealOneForm E M} {x : M}

/-- The alternating form in one variable with the values of the covector field. -/
def toRoughForm (α : RealOneForm E M) : RoughForm 𝓘(ℝ,E) M ℝ 1 :=
  fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ,E) x) ℝ (0 : Fin 1) (α x)

theorem toRoughForm_apply (α : RealOneForm E M) (x : M) (v : Fin 1 → TangentSpace 𝓘(ℝ,E) x) :
    α.toRoughForm x v = α x (v 0) := rfl

/-- The covector field with the values of an alternating form in one variable. -/
def ofRoughForm (φ : RoughForm 𝓘(ℝ,E) M ℝ 1) : RealOneForm E M :=
  fun x ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ,E) x) ℝ (0 : Fin 1)).symm (φ x)

theorem toRoughForm_ofRoughForm (φ : RoughForm 𝓘(ℝ,E) M ℝ 1) : (ofRoughForm φ).toRoughForm = φ :=
  funext fun _ ↦ Equiv.apply_symm_apply _ _

theorem ofRoughForm_toRoughForm (α : RealOneForm E M) : ofRoughForm α.toRoughForm = α :=
  funext fun _ ↦ Equiv.symm_apply_apply _ _

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Near a point a local primitive agrees with a global smooth function. -/
theorem HasPrimitiveAt.exists_smoothForm {u : M → ℝ} (h : α.HasPrimitiveAt u x) :
    ∃ f : SmoothForm 𝓘(ℝ,E) M ℝ 0,
      ∀ᶠ y in 𝓝 x, (mextDerivₗ 𝓘(ℝ,E) 0 f).val y = α.toRoughForm y := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp h
  have hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ u U := fun y hy ↦ (hU hy).1.contMDiffWithinAt
  obtain ⟨g,hg⟩ := hs.exists_contMDiffMap_eventuallyEq (ho.mem_nhds hx)
  refine ⟨SmoothForm.ofFunction g,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hg,ho.mem_nhds hx] with y hy hyU
  rw [mextDerivₗ_apply,SmoothForm.coe_ofFunction,mextDeriv_ofFunction,
    mvfderiv_congr E (show (g : M → ℝ) =ᶠ[𝓝 y] u from hy),(hU hyU).2]
  rfl

theorem LocallyExact.isSmoothForm (h : α.LocallyExact) : IsSmoothForm 𝓘(ℝ,E) ∞ α.toRoughForm := by
  rw [isSmoothForm_def]
  intro x
  obtain ⟨u,hu⟩ := h x
  obtain ⟨f,hf⟩ := hu.exists_smoothForm
  apply ((mextDerivₗ 𝓘(ℝ,E) 0 f).isSmoothForm.contMDiff x).congr_of_eventuallyEq
  filter_upwards [hf] with y hy
  rw [hy]

theorem LocallyExact.mextDeriv_eq_zero (h : α.LocallyExact) : mextDeriv α.toRoughForm = 0 := by
  funext x
  obtain ⟨u,hu⟩ := h x
  obtain ⟨f,hf⟩ := hu.exists_smoothForm
  rw [← mextDeriv_congr_of_eventuallyEq hf,mextDerivₗ_apply]
  exact congrFun f.mextDeriv_mextDeriv x

/-- The converse uses the Poincaré lemma for alternating forms. -/
theorem locallyExact_ofRoughForm {φ : RoughForm 𝓘(ℝ,E) M ℝ 1} (hφ : IsSmoothForm 𝓘(ℝ,E) ∞ φ)
    (hc : mextDeriv φ = 0) : (ofRoughForm φ).LocallyExact := by
  intro x
  obtain ⟨U,hU,ψ,hψ,he⟩ := exists_mextDeriv_eq_nhds (r := ⊤) le_top hφ
    (Eventually.of_forall (f := 𝓝 x) fun y ↦ congrFun hc y)
  let u : M → ℝ := fun y ↦ ψ y 0
  have hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u := by
    rw [RoughForm.eq_ofFunction ψ,isSmoothForm_ofFunction_iff] at hψ
    exact hψ
  refine ⟨u,?_⟩
  filter_upwards [hU] with y hy
  refine ⟨hu y,?_⟩
  have h := he y hy
  rw [RoughForm.eq_ofFunction ψ,mextDeriv_ofFunction] at h
  exact (Equiv.eq_symm_apply _).mpr h

end RealOneForm

open TauCeti

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ E] [T2Space M]

/-- The two spaces of smooth closed one-forms, with equal values on tangent vectors. -/
def closedOneFormEquiv : closedOneForms E M ≃ₗ[ℝ] closedForms 𝓘(ℝ,E) M 1 where
  toFun α := ⟨⟨α.val.toRoughForm,
      (mem_closedOneForms.mp α.property).locallyExact.isSmoothForm.mem_smoothBundleForms⟩,
    (mem_closedForms _ _).mpr (mem_closedOneForms.mp α.property).locallyExact.mextDeriv_eq_zero⟩
  invFun φ := ⟨RealOneForm.ofRoughForm φ.val.val,mem_closedOneForms.mpr
    (RealOneForm.locallyExact_ofRoughForm φ.val.isSmoothForm
      ((mem_closedForms _ _).mp φ.property)).closed⟩
  left_inv α := Subtype.ext α.val.ofRoughForm_toRoughForm
  right_inv φ := Subtype.ext (Subtype.ext (RealOneForm.toRoughForm_ofRoughForm φ.val.val))
  map_add' α η := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    ext v
    rfl
  map_smul' r α := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    ext v
    rfl

variable {E M}

theorem closedOneFormEquiv_apply (α : closedOneForms E M) (x : M)
    (v : Fin 1 → TangentSpace 𝓘(ℝ,E) x) :
    (closedOneFormEquiv E M α).val.val x v = α.val x (v 0) := rfl

theorem closedOneFormEquiv_mem_exactForms (α : closedOneForms E M) :
    (closedOneFormEquiv E M α).val ∈ exactForms 𝓘(ℝ,E) M 1 ↔ α.val.Exact := by
  rw [exactForms_succ]
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun y ↦ f.val y 0,f.contMDiff_apply_zero,funext fun x ↦ ?_⟩
    ext v
    rw [← mextDerivₗ_zero_apply f x v,hf]
    rfl
  · rintro ⟨u,hu,he⟩
    let g : C^∞⟮𝓘(ℝ,E),M;𝓘(ℝ),ℝ⟯ := ⟨u,hu⟩
    refine ⟨SmoothForm.ofFunction g,Subtype.ext (funext fun x ↦ ?_)⟩
    rw [mextDerivₗ_apply,SmoothForm.coe_ofFunction,mextDeriv_ofFunction]
    exact congrArg _ (congrFun he x)

variable (E M)

/-- The first de Rham group as a quotient of covector fields agrees with
the first cohomology of the complex of alternating forms. -/
def firstDeRhamFormEquiv : FirstDeRham E M ≃ₗ[ℝ] deRhamCohomology 𝓘(ℝ,E) M 1 := by
  let f : closedOneForms E M →ₗ[ℝ] deRhamCohomology 𝓘(ℝ,E) M 1 :=
    (deRhamCohomology.mk 𝓘(ℝ,E) 1).comp (closedOneFormEquiv E M).toLinearMap
  have hs : Surjective f :=
    (deRhamCohomology.mk_surjective 𝓘(ℝ,E) 1).comp (closedOneFormEquiv E M).surjective
  have hk : LinearMap.ker f = exactOneForms E M := by
    ext α
    exact (deRhamCohomology.mk_eq_zero_iff 𝓘(ℝ,E) 1 _).trans
      ((closedOneFormEquiv_mem_exactForms α).trans mem_exactOneForms.symm)
  exact (Submodule.quotEquivOfEq (M := ↥(closedOneForms E M)) _ _ hk.symm).trans
    (f.quotKerEquivOfSurjective hs)

theorem firstDeRhamFormEquiv_mk (α : closedOneForms E M) :
    firstDeRhamFormEquiv E M (Submodule.Quotient.mk α) =
      deRhamCohomology.mk 𝓘(ℝ,E) 1 (closedOneFormEquiv E M α) := rfl

end ComplexGeometry
