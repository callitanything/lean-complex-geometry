module

public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Surface.OneForm.Divisor.Divisibility
import ComplexGeometry.Surface.OneForm.Divisor.Contraction
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Enlarging the divisor along a curve of zeros of the tangent map
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicOneForms

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type} {D : LineCocycle E X ι} {s : D.sections}
  {α β : holomorphicOneForms E X}
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y}
  (hV : (let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
      ∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x))
  (hv : ∀ x : X, s.val x • (V x : E) = surfaceVector e (α.val x).toLinearMap)

include hV hv in
/-- Repeated divisibility is allowed along components already present
in the divisor. Vanishing is required of the quotient on the whole
reduced support. -/
theorem dividesForm_tensor_of_vanishing {κ : Type} {A : LineCocycle E X κ}
    {t : A.sections} {C : Set X} (hr : A.IsReducedSection t C)
    (hz : ∀ x ∈ C, V x = 0) :
    DividesForm (D.tensorSections A s t) α := by
  let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
  intro x v
  let F := fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
    modelDifferential E E (chartAt E x) y (V y)
  let q : E →ₗ[ℂ] ℂ := (surfaceVector e).symm.toLinearMap.flip v
  have hq : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ q (F y)) x :=
    q.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x (hV x)
  have h₀ : ∀ᶠ y in 𝓝 x, y ∈ C → q (F y) = 0 := by
    filter_upwards with y hy
    dsimp only [F]
    rw [hz y hy]
    change q (_ • modelDifferential E E (chartAt E x) y (0 : E)) = 0
    rw [map_zero,smul_zero,map_zero]
  obtain ⟨g,hg,he⟩ := (hr _ _ (A.mem_domain x)).divides _ hq h₀
  refine ⟨g,hg,?_⟩
  filter_upwards [he,(D.domain _).isOpen.eventually_mem (D.mem_domain x),
    (chartAt E x).open_source.eventually_mem (mem_chart_source E x)] with y hy hd hc
  have hh : D.coeff s.val (D.indexAt x) y • F y =
      surfaceVector e (chartCovector α.val x y).toLinearMap := by
    dsimp only [F, modelDifferential]
    rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ,E)) hc]
    exact contracted_product e hc hd (hv y)
  change (D.tensor A).coeff (s.val * t.val) (D.indexAt x, A.indexAt x) y * g y = _
  change q (F y) = A.coeff t.val (A.indexAt x) y * g y at hy
  rw [tensor_coeff_mul,mul_assoc,← hy,← smul_eq_mul,← map_smul,hh]
  exact congrArg (fun p : E →ₗ[ℂ] ℂ ↦ p v) ((surfaceVector e).symm_apply_apply _)

end ComplexGeometry.holomorphicOneForms
