module
import ComplexGeometry.Surface.Intersection.Equation.ChartWedge
public import ComplexGeometry.LineBundle.Canonical.Basic
import ComplexGeometry.Manifold.Open.OpenDifferential
public import ComplexGeometry.Algebra.AlternatingForm.PlaneWedge
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.Function.Basic
import ComplexGeometry.Manifold.Product.ProductDifferential

/-! # The wedge of two holomorphic differentials as a canonical section -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] (k : Basis (Fin 2) ℂ E)
  (f g : HolomorphicFunction E X)

/-- The wedge of differentials, written in each preferred canonical frame. -/
def differentialWedge : (canonicalLine E X).sections := ⟨
  fun x ↦ planeWedge k (modelDifferential E ℂ f x) (modelDifferential E ℂ g x), by
  apply (canonicalLine E X).mem_sections_iff_at_index.mpr
  intro a
  have hf := f.contMDiff a
  have hg := g.contMDiff a
  apply (contMDiffAt_chartWedge k hf hg).congr_of_eventuallyEq
  filter_upwards [(chartAt E a).open_source.mem_nhds (mem_chart_source E a)] with y hy
  change transition E y a y * planeWedge k (modelDifferential E ℂ f y)
    (modelDifferential E ℂ g y) = chartWedge k f g a y
  exact (chartWedge_eq k f g hy).symm⟩

@[simp] theorem differentialWedge_apply (x : X) :
    (differentialWedge k f g).val x =
      planeWedge k (modelDifferential E ℂ f x) (modelDifferential E ℂ g x) := rfl


omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- Constant changes of two primitives scale the differential wedge by the
product of the two constants. The equalities only need to hold near the point. -/
theorem planeWedge_of_eventually_eq_const_mul {f₁ f₂ g₁ g₂ : X → ℂ} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f₁ x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g₁ x) (a b : ℂ)
    (he₁ : f₂ =ᶠ[𝓝 x] (fun y ↦ a * f₁ y))
    (he₂ : g₂ =ᶠ[𝓝 x] (fun y ↦ b * g₁ y)) :
    planeWedge k (modelDifferential E ℂ f₂ x) (modelDifferential E ℂ g₂ x) =
      (a * b) * planeWedge k (modelDifferential E ℂ f₁ x) (modelDifferential E ℂ g₁ x) := by
  have hf' (v : E) : modelDifferential E ℂ f₂ x v = a * modelDifferential E ℂ f₁ x v := by
    have he := DFunLike.congr_fun (he₁.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) v
    change modelDifferential E ℂ f₂ x v = modelDifferential E ℂ (fun y ↦ a * f₁ y) x v at he
    rw [he]
    have hc : modelDifferential E ℂ (fun _ : X ↦ a) x v = 0 := by
      change (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (fun _ : X ↦ a) x) v = 0
      rw [mfderiv_const]
      rfl
    have h := modelDifferential_mul (f := fun _ : X ↦ a) contMDiffAt_const hf v
    rw [hc, mul_zero, add_zero] at h
    exact h
  have hg' (v : E) : modelDifferential E ℂ g₂ x v = b * modelDifferential E ℂ g₁ x v := by
    have he := DFunLike.congr_fun (he₂.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) v
    change modelDifferential E ℂ g₂ x v = modelDifferential E ℂ (fun y ↦ b * g₁ y) x v at he
    rw [he]
    have hc : modelDifferential E ℂ (fun _ : X ↦ b) x v = 0 := by
      change (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (fun _ : X ↦ b) x) v = 0
      rw [mfderiv_const]
      rfl
    have h := modelDifferential_mul (f := fun _ : X ↦ b) contMDiffAt_const hg v
    rw [hc, mul_zero, add_zero] at h
    exact h
  simp only [planeWedge,hf',hg']
  ring


omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The preferred-coordinate differential of a restriction is unchanged. -/
theorem modelDifferential_restrict_open (U : Opens X) (f : HolomorphicFunction E X) (x : U) :
    modelDifferential E ℂ (f ∘ (Subtype.val : U → X)) x = modelDifferential E ℂ f x.val := by
  have he := mfderiv_comp x ((f.contMDiff x.val).mdifferentiableAt (by simp))
    ((contMDiff_subtypeVal (I := 𝓘(ℂ,E)) (U := U) (n := ∞) x).mdifferentiableAt (by simp))
  have he' : modelDifferential E ℂ (f ∘ (Subtype.val : U → X)) x =
      (modelDifferential E ℂ f x.val).comp (modelDifferential E E (Subtype.val : U → X) x) :=
    congrArg ContinuousLinearMap.toLinearMap he
  rw [modelDifferential_openVal,LinearMap.comp_id] at he'
  exact he'


omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The preferred-coordinate differential of an inclusion of opens is the identity. -/
theorem modelDifferential_openInclusion {U V : Opens X} (h : U ≤ V) (x : U) :
    modelDifferential E E (Opens.inclusion h) x = LinearMap.id := by
  have he := mfderiv_comp x
    ((contMDiff_subtypeVal (I := 𝓘(ℂ,E)) (U := V) (n := ∞) (Opens.inclusion h x)).mdifferentiableAt (by simp))
    ((contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) h x).mdifferentiableAt (by simp))
  have he' : modelDifferential E E (Subtype.val : U → X) x =
      (modelDifferential E E (Subtype.val : V → X) (Opens.inclusion h x)).comp
        (modelDifferential E E (Opens.inclusion h) x) := congrArg ContinuousLinearMap.toLinearMap he
  rw [modelDifferential_openVal,modelDifferential_openVal,LinearMap.id_comp] at he'
  exact he'.symm

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- Restriction of a holomorphic function preserves its preferred-coordinate differential. -/
theorem modelDifferential_inclusion_comp {U V : Opens X} (h : U ≤ V)
    (f : HolomorphicFunction E V) (x : U) :
    modelDifferential E ℂ (f ∘ Opens.inclusion h) x =
      modelDifferential E ℂ f (Opens.inclusion h x) := by
  have he := mfderiv_comp x ((f.contMDiff (Opens.inclusion h x)).mdifferentiableAt (by simp))
    ((contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) h x).mdifferentiableAt (by simp))
  have he' : modelDifferential E ℂ (f ∘ Opens.inclusion h) x =
      (modelDifferential E ℂ f (Opens.inclusion h x)).comp
        (modelDifferential E E (Opens.inclusion h) x) := congrArg ContinuousLinearMap.toLinearMap he
  rw [modelDifferential_openInclusion h,LinearMap.comp_id] at he'
  exact he'

end ComplexGeometry
