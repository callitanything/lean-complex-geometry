module

public import ComplexGeometry.Sheaf.HolomorphicForm.Differential
public import ComplexGeometry.Sheaf.HolomorphicForm.DegreeZero
public import ComplexGeometry.Sheaf.HolomorphicForm.DegreeOne
public import ComplexGeometry.Sheaf.HolomorphicForm.TopDegree
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Exterior
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Gradient
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# The exterior derivative on functions and on surfaces

On functions it is the differential. On a surface, evaluation on a basis
turns the derivative of one-forms into the earlier map to the canonical
line. Hence the earlier complex of a surface is a special case, with
coefficient one.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicForm

open HolomorphicDeRham (representative_eventuallyEq)

open CategoryTheory Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : Opens X} {x : X}

private theorem differential_scalar {f : X → ℂ} (h : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ) f x) :
    differential (fun y ↦ scalarEquiv E (f y)) x = covectorEquiv E (mvfderiv 𝓘(ℂ,E) f x) := by
  have hc : inChart (fun y ↦ scalarEquiv E (f y)) x =
      fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℂ E (Fin 0) ((f ∘ (chartAt E x).symm) y) := by
    funext y
    ext v
    rfl
  have hd : mvfderiv 𝓘(ℂ,E) f x = fderiv ℂ (f ∘ (chartAt E x).symm) (chartAt E x x) := by
    refine h.mfderiv.trans ?_
    rw [modelWithCornersSelf_coe,range_id,fderivWithin_univ]
    rfl
  rw [differential,hc,extDeriv_constOfIsEmpty,hd]
  rfl

/-- The derivative of a function, viewed as a zero-form, is its gradient as a one-form. -/
theorem derivative_zeroSections (f : HolomorphicFunction E U) :
    derivative (zeroSectionsEquiv U f) = oneSectionsEquiv U (HolomorphicDeRham.gradient f) :=
  sections_ext fun y ↦ (derivative_eq_of_eventuallyEq _ y (representative_eventuallyEq
    (fun z ↦ by rw [holomorphicGerms.extend_apply _ z.property]; rfl) y.property)).trans
      (differential_scalar
        ((holomorphicGerms.contMDiffAt_extend f y.property).mdifferentiableAt (by simp)))

variable (e : Basis (Fin 2) ℂ E)

omit [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The coordinate differential on a surface is the exterior derivative
evaluated on the basis, with the same sign. -/
theorem extDeriv_covector {α : E → E →L[ℂ] ℂ} {x : E} (h : DifferentiableAt ℂ α x) :
    extDeriv (fun y ↦ covectorEquiv E (α y)) x e = HolomorphicDeRham.exterior e α x := by
  have he : (e : Fin 2 → E) = ![e 0,e 1] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact TauCeti.extDeriv_ofSubsingletonLIE_apply_pair h (e 0) (e 1)

private theorem topEquiv_differential {α : X → E →L[ℂ] ℂ} (h : HolomorphicDeRham.RegularAt α x) :
    topEquiv e (differential (fun y ↦ covectorEquiv E (α y)) x) =
      HolomorphicDeRham.differential e α x := by
  have hc : inChart (fun y ↦ covectorEquiv E (α y)) x =
      fun y ↦ covectorEquiv E (HolomorphicDeRham.inChart α x y) :=
    funext fun _ ↦ inFrame_covectorEquiv α
  rw [topEquiv_apply,differential,hc]
  exact extDeriv_covector e ((h.inChart (mem_chart_source E x)).differentiableAt (by simp))

/-- On a surface, the derivative of a covector section agrees with the exterior section
evaluated in the given basis order. -/
theorem derivative_oneSections [FiniteDimensional ℂ E] (s : HolomorphicDeRham.sections E U) :
    topSectionsEquiv e U (derivative (oneSectionsEquiv U s)) =
      HolomorphicDeRham.exteriorSection e s := by
  apply Subtype.ext
  funext y
  refine (congrArg (topEquiv e) (derivative_eq_of_eventuallyEq _ y (representative_eventuallyEq
    (α := fun z ↦ covectorEquiv E (HolomorphicDeRham.representative s.val z))
    (fun z ↦ by rw [HolomorphicDeRham.representative_apply _ z.property]; rfl) y.property))).trans ?_
  exact topEquiv_differential e (HolomorphicDeRham.regular s y.property)

variable (E X) in
/-- In degree zero the derivative is the differential of functions. -/
theorem zeroIso_derivativeMap : additiveSheafMap (zeroIso E X).hom ≫ derivativeMap E X 0 =
    HolomorphicDeRham.d₀ E X ≫ additiveSheafMap (oneIso E X).hom := by
  ext U f
  let V : Opens X := unop U
  let g : HolomorphicFunction E V := f
  exact (congrArg derivative (zeroIso_hom_app V g)).trans
    ((derivative_zeroSections g).trans (oneIso_hom_app V (HolomorphicDeRham.gradient g)).symm)

variable (X) in
/-- On a surface the derivative of one-forms is the earlier map to the
canonical line. -/
theorem oneIso_derivativeMap_topIso [FiniteDimensional ℂ E] :
    additiveSheafMap (oneIso E X).hom ≫ derivativeMap E X 1 ≫ additiveSheafMap (topIso X e).hom =
      HolomorphicDeRham.d₁ X e := by
  ext U s
  let V : Opens X := unop U
  let t : HolomorphicDeRham.sections E V := s
  exact (congrArg (fun u ↦ (topIso X e).hom.val.app (op V) (derivative u)) (oneIso_hom_app V t)).trans
    ((topIso_hom_app e V _).trans (derivative_oneSections e t))

end ComplexGeometry.HolomorphicForm
