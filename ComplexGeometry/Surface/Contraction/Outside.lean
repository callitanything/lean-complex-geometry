module

public import ComplexGeometry.Surface.Contraction.Manifold
public import ComplexGeometry.Surface.Blowup.Canonical.Modification
public import ComplexGeometry.Surface.Exceptional.RationalIntersection
public import ComplexGeometry.Surface.Contraction.Atlas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The biholomorphic complement of the exceptional curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

namespace Contraction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ}
variable (D : Contraction e i)

variable [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]


theorem contMDiffAt_rep {y : D.Space} (hy : y ≠ D.center) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.rep y := by
  rw [contMDiffAt_iff_source]
  let u := chartAt E (D.rep y)
  have hx : D.rep y ∉ range i := fun h ↦ hy ((D.project_rep y).symm.trans
    (D.project_eq_center.mpr h))
  have hu : u (D.rep y) ∈ u.target := u.map_source (mem_chart_source E _)
  have hv : u.symm (u (D.rep y)) ∉ range i := by
    rwa [u.left_inv (mem_chart_source E _)]
  have h₁ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ u.symm (u (D.rep y)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas _) hu
  have h₂ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (D.rep ∘ (chartAt E y).symm) (chartAt E y y) := by
    rw [D.chartAt_outside hy]
    exact (D.contMDiffAt_rep_project hv).comp (f := u.symm) _ h₁
  exact h₂.contMDiffWithinAt

def outsideDiffeomorph : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) D.Space X ∞ where
  toPartialEquiv := D.outside.toPartialEquiv
  open_source := D.outside.open_source
  open_target := D.outside.open_target
  contMDiffOn_toFun := fun _ h ↦ (D.contMDiffAt_rep h).contMDiffWithinAt
  contMDiffOn_invFun := D.holomorphic.contMDiffOn

theorem isLocalDiffeomorphAt_project {x : X} (hx : x ∉ range i) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.project x :=
  D.outsideDiffeomorph.symm.isLocalDiffeomorphAt _ _ _ hx

theorem isLocalDiffeomorphOn_rep :
    IsLocalDiffeomorphOn 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.rep {D.center}ᶜ :=
  fun x ↦ D.outsideDiffeomorph.isLocalDiffeomorphAt _ _ _ x.property

omit [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem image_rep : D.rep '' {D.center}ᶜ = (range i)ᶜ := by
  ext x
  refine ⟨?_,fun h ↦ ⟨D.project x, mt D.project_eq_center.mp h, D.rep_project h⟩⟩
  rintro ⟨y,hy,rfl⟩ h
  exact hy ((D.project_rep y).symm.trans (D.project_eq_center.mpr h))

theorem dense_image_rep : Dense (D.rep '' {D.center}ᶜ) := by
  let := e.symm.toLinearEquiv.finiteDimensional
  rw [D.image_rep]
  have ht := (D.curve.isSmoothHypersurface (finrank_eq_two e)).isDefiningSection
  exact ht.dense_ne_zero.mono fun x hx ↦ mt (ht.zero_iff x).mpr hx

end Contraction

end ComplexGeometry
