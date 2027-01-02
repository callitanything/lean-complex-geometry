module

import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Curve.Sphere.Charts
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The two directions of a point blow-up
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

def angle (c : Bool) : OpenPartialHomeomorph RiemannSphere ℂ :=
  chartAt ℂ (if c then infinity else (↑(0 : ℂ) : RiemannSphere))

@[simp] theorem angle_false : angle false = affine := rfl

@[simp] theorem angle_true : angle true = atInfinity := rfl

@[simp] theorem angle_target (c : Bool) : (angle c).target = univ := by
  cases c
  · rfl
  · exact atInfinity_target

def index (p : RiemannSphere) : Bool := p.elim true (fun _ ↦ false)

theorem mem_angle (p : RiemannSphere) : p ∈ (angle (index p)).source := by
  induction p using OnePoint.rec with
  | infty => exact mem_chart_source ℂ infinity
  | coe z => exact mem_chart_source ℂ (↑z : RiemannSphere)

theorem contMDiffAt_angle {c : Bool} {p : RiemannSphere} (hp : p ∈ (angle c).source) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (angle c) p :=
  contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) hp

theorem contMDiffAt_angle_symm (c : Bool) (z : ℂ) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (angle c).symm z := by
  have hz : z ∈ (angle c).target := by simp
  exact contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas _) hz

/-- Homogeneous coordinates away from the origin. -/
def slope (p : ℂ × ℂ) : RiemannSphere :=
  if p.1 = 0 then infinity else ↑(p.2 / p.1)

theorem slope_fst {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    slope p = (angle false).symm (p.2 / p.1) := by
  simp [slope, hp]

theorem slope_snd {p : ℂ × ℂ} (hp : p.2 ≠ 0) :
    slope p = (angle true).symm (p.1 / p.2) := by
  by_cases h : p.1 = 0
  · simp [slope, h, atInfinity_symm]
  · simp [slope, h, atInfinity_symm, reciprocal_coe (div_ne_zero h hp)]

theorem contMDiffAt_slope {p : ℂ × ℂ} (hp : p ≠ 0) :
    ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ slope p := by
  by_cases h : p.1 = 0
  · have hn : p.2 ≠ 0 := fun he ↦ hp (Prod.ext h he)
    have hr : ContDiffAt ℂ ∞ (fun z : ℂ × ℂ ↦ z.1 / z.2) p :=
      contDiffAt_fst.div contDiffAt_snd hn
    apply ((contMDiffAt_angle_symm true _).comp p
      (contMDiffAt_iff_contDiffAt.mpr hr)).congr_of_eventuallyEq
    exact (continuous_snd.continuousAt.eventually_ne hn).mono fun _ he ↦ slope_snd he
  · have hr : ContDiffAt ℂ ∞ (fun z : ℂ × ℂ ↦ z.2 / z.1) p :=
      contDiffAt_snd.div contDiffAt_fst h
    apply ((contMDiffAt_angle_symm false _).comp p
      (contMDiffAt_iff_contDiffAt.mpr hr)).congr_of_eventuallyEq
    exact (continuous_fst.continuousAt.eventually_ne h).mono fun _ he ↦ slope_fst he

end PointBlowup

end ComplexGeometry
