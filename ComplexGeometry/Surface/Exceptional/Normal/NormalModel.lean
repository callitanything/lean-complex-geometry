module

import ComplexGeometry.Surface.Blowup.PointBlowupManifold
public import ComplexGeometry.Analysis.Cousin.GrowthPartition
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weighted normal coordinates on the blow-up of the affine plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighborhood

open PointBlowup ProjectiveGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (e : E ≃L[ℂ] ℂ × ℂ) {y : PointBlowup e (0 : E)}

theorem plane_chart (x : E) : centeredChart e (0 : E) x = e x := by
  rw [centeredChart_apply]
  change e (x - (0 : E)) = e x
  rw [sub_zero]

theorem plane_incidence {c : Bool} (hy : y.direction ∈ (angle c).source) :
    model c (axis c (e y.base),angle c y.direction) = e y.base := by
  have h : y ∈ coordSource e (0 : E) c := ⟨mem_univ _,hy⟩
  simpa only [coordMap,plane_chart] using model_coordMap e (0 : E) h

theorem model_norm (c : Bool) (t z : ℂ) : ‖model c (t,z)‖ = ‖t‖ * weight z := by
  cases c
  · change max ‖t‖ ‖t*z‖ = _
    rw [weight,norm_mul,mul_max_of_nonneg _ _ (norm_nonneg _),mul_one]
  · change max ‖t*z‖ ‖t‖ = _
    rw [weight,norm_mul,mul_max_of_nonneg _ _ (norm_nonneg _),mul_one,max_comm]

theorem plane_norm {c : Bool} (hy : y.direction ∈ (angle c).source) :
    ‖axis c (e y.base)‖ * weight (angle c y.direction) = ‖e y.base‖ := by
  rw [← model_norm,plane_incidence e hy]

theorem plane_direction (y : PointBlowup e (0 : E)) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ PointReplacement.direction y :=
  contMDiffAt_direction_on e (0 : E) (mem_univ _)

theorem plane_axis (c : Bool) (y : PointBlowup e (0 : E)) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun v : PointBlowup e (0 : E) ↦ axis c (e v.base)) y := by
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ e y.base :=
    contMDiffAt_iff_contDiffAt.mpr e.contDiff.contDiffAt
  exact ((contDiff_axis c).contDiffAt.contMDiffAt.comp y.base hc).comp y
    (contMDiff_blowdown e (0 : E) y)

theorem axis_transfer (hy : y.direction ∈ atInfinity.source) :
    (e y.base).1 = (e y.base).2 * atInfinity y.direction :=
  (congrArg Prod.fst (plane_incidence e (c := true) hy)).symm

def tube (ρ : ℝ) : Set (PointBlowup e (0 : E)) := {v | ‖e v.base‖ < ρ}

theorem tube_open (ρ : ℝ) : IsOpen (tube e ρ) :=
  isOpen_lt (e.continuous.comp (continuous_blowdown e (0 : E))).norm continuous_const

theorem exceptional_mem_tube {ρ : ℝ} (hr : 0 < ρ) (x : RiemannSphere) :
    exceptional e (0 : E) x ∈ tube e ρ := by
  change ‖e (0 : E)‖ < ρ
  simpa using hr

end ExceptionalNeighborhood

end ComplexGeometry
