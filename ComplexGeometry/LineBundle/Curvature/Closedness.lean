module

public import ComplexGeometry.LineBundle.Curvature.Form
public import ComplexGeometry.Surface.Period.Pointwise.Trace
public import TauCeti.Geometry.Manifold.DeRham.Basic
import ComplexGeometry.Surface.Period.Potential.SmoothExtension
import ComplexGeometry.Surface.Period.Trace.Criterion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Closedness and invariance of the curvature form
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Curvature
set_option maxHeartbeats 970000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℂ,E)
local notation "D" => 𝓘(ℝ,ℂ)
local notation "J" => 𝓘(ℂ)

variable {x : M}

variable {ι : Type*} {L : LineCocycle E M ι} (a : Weight L)
variable [T2Space M]

namespace Weight

theorem locally_differential (x : M) :
    ∃ θ : SmoothForm R M ℝ 1, ∀ᶠ y in 𝓝 x, a.raw y = mextDeriv θ.val y := by
  obtain ⟨θ,hθ⟩ := gauge_local (z:=fun _ ↦ 0) (a.smooth_near (L.mem_domain x))
    (Eventually.of_forall fun _ ↦ contMDiffAt_const)
  refine ⟨θ,?_⟩
  filter_upwards [hθ,(L.domain (L.indexAt x)).isOpen.eventually_mem (L.mem_domain x)]
    with y hy hiy
  exact (a.raw_eq hiy).trans hy.2.symm

theorem smooth_raw : IsSmoothForm R ∞ a.raw := by
  apply smooth_form_of_local
  intro y
  obtain ⟨θ,hh⟩ := a.locally_differential y
  exact ⟨mextDerivₗ R 1 θ,by rw [mextDerivₗ_apply];exact hh⟩

/-- The global real curvature form assembled from the local weights. -/
def form : SmoothForm R M ℝ 2 := ⟨a.raw, a.smooth_raw.mem_smoothBundleForms⟩

/-- On each cocycle domain the curvature is minus twice `ddbarForm` of the weight. -/
theorem form_apply {i : ι} (hi : x ∈ L.domain i) :
    a.form.val x = (-2 : ℝ) • ddbarForm E (a.u i) x := a.raw_eq hi

/-- The real curvature form is closed. -/
theorem closed : a.form ∈ closedForms R M 2 := by
  rw [mem_closedForms]
  funext y
  obtain ⟨θ,hh⟩ := a.locally_differential y
  exact (mextDeriv_congr_of_eventuallyEq hh).trans (congrFun (derivative_smooth θ).2 y)

theorem invariant (x : M) : Invariant (E:=E) (a.form.val x) := by
  intro v w
  rw [a.form_apply (L.mem_domain x)]
  change (-2 : ℝ) • ddbarForm E _ x ![I • v,I • w] =
      (-2 : ℝ) • ddbarForm E _ x ![v,w]
  rw [ddbarForm_apply_I_smul]

end Weight
end ComplexGeometry.SurfaceAnalysis.Curvature
