module

public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Surface.Blowup.PointBlowupManifold
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A transverse holomorphic line in every direction of the blow-up
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighborhood

open PointBlowup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (e : E ≃L[ℂ] ℂ × ℂ) {y : PointBlowup e (0 : E)}

/-- The strict transform of the line in the chosen direction. -/
def ray (x : RiemannSphere) (t : ℂ) : PointBlowup e (0 : E) :=
  coordInv e (0 : E) (index x) (t,angle (index x) x)

@[simp] theorem ray_zero (x : RiemannSphere) : ray e x 0 = exceptional e (0 : E) x := by
  unfold ray coordInv
  rw [ite_eq_left rfl,(angle (index x)).left_inv (mem_angle x)]

@[simp] theorem ray_direction (x : RiemannSphere) (t : ℂ) : (ray e x t).direction = x := by
  have hm : (t,angle (index x) x) ∈ coordTarget e (0 : E) (index x) :=
    mem_univ _
  rw [ray,direction_coordInv e (0 : E) hm,(angle (index x)).left_inv (mem_angle x)]

theorem ray_base (x : RiemannSphere) (t : ℂ) :
    (ray e x t).base = e.symm (model (index x) (t,angle (index x) x)) := by
  rw [ray,base_coordInv,centeredChart_symm_apply]
  change _ + (0 : E) = _
  rw [add_zero]

theorem regular_ray (x : RiemannSphere) (t : ℂ) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ (ray e x) t := by
  apply (PointBlowup.contMDiffAt_iff e (0 : E)).mpr
  constructor
  · have he : blowdown e (0 : E) ∘ ray e x =
        e.symm ∘ model (index x) ∘ (fun s ↦ (s,angle (index x) x)) :=
      funext (ray_base e x)
    rw [he]
    exact contMDiffAt_iff_contDiffAt.mpr
      (e.symm.contDiff.comp ((contDiff_model _).comp (contDiff_id.prodMk contDiff_const))).contDiffAt
  · intro _
    have he : PointReplacement.direction ∘ ray e x = fun _ ↦ x := funext (ray_direction e x)
    rw [he]
    exact contMDiffAt_const

theorem ray_fst (z t : ℂ) : (e (ray e (↑z : RiemannSphere) t).base).1 = t := by
  rw [ray_base,e.apply_symm_apply]
  rfl

theorem ray_snd (t : ℂ) : (e (ray e infinity t).base).2 = t := by
  rw [ray_base,e.apply_symm_apply]
  rfl

end ExceptionalNeighborhood

end ComplexGeometry
