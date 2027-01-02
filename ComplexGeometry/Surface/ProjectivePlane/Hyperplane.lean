module

import ComplexGeometry.Surface.ProjectivePlane.Atlas
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Surface.ProjectivePlane.Charts

/-!
# The hyperplane line and its coordinate sections on the plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Projectivization

theorem contMDiffAt_coordinate_ratio (i j : Fin 3) {x : ProjectivePlane}
    (hx : x ∈ patch j) :
    ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (fun p : ProjectivePlane ↦ p.rep i / p.rep j) x := by
  have h := (isLocalDiffeomorphAt_affine j hx).contMDiffAt
  apply (((contDiff_normalized_apply j i).contMDiff.contMDiffAt).comp x h).congr_of_eventuallyEq
  filter_upwards [(isOpen_patch j).mem_nhds hx] with y hy
  have ht := congrFun (normalized_ratios j y.rep hy) i
  change y.rep j * normalized j (affine j y) i = y.rep i at ht
  exact (div_eq_iff (show y.rep j ≠ 0 from hy)).mpr (ht.symm.trans (mul_comm _ _))

/-- On the patch with pivot i, the local frame is the i-th coordinate. -/
def hyperplane : LineCocycle (ℂ × ℂ) ProjectivePlane (Fin 3) where
  domain i := ⟨patch i,isOpen_patch i⟩
  indexAt p := (exists_mem_patch p).choose
  mem_domain p := (exists_mem_patch p).choose_spec
  factor i j p := p.rep i / p.rep j
  regular i j _ hx := (contMDiffAt_coordinate_ratio i j hx.2).contMDiffWithinAt
  self _ _ h := div_self h
  comp i j k p _ hj _ := by
    have hn : p.rep j ≠ 0 := hj
    rw [mul_comm,div_mul_div_cancel₀ hn]

theorem hyperplane_coeff (i j : Fin 3) (p : ProjectivePlane) :
    hyperplane.coeff (fun q ↦ q.rep i / q.rep (hyperplane.indexAt q)) j p = p.rep i / p.rep j := by
  have h : p.rep (hyperplane.indexAt p) ≠ 0 := hyperplane.mem_domain p
  change p.rep _ / p.rep j * (p.rep i / p.rep (hyperplane.indexAt p)) = _
  rw [mul_comm,div_mul_div_cancel₀ h]

/-- A coordinate as a section, including at its zero hyperplane. -/
def coordinateSection (i : Fin 3) : hyperplane.sections :=
  ⟨fun q ↦ q.rep i / q.rep (hyperplane.indexAt q),by
    intro j
    rw [show hyperplane.coeff (fun q ↦ q.rep i / q.rep (hyperplane.indexAt q)) j =
      fun p ↦ p.rep i / p.rep j from funext (hyperplane_coeff i j)]
    exact fun x hx ↦ (contMDiffAt_coordinate_ratio i j hx).contMDiffWithinAt⟩

theorem coordinateSection_ne_zero_iff (i : Fin 3) (p : ProjectivePlane) :
    (coordinateSection i).val p ≠ 0 ↔ p ∈ (affine i).source := by
  have h : p.rep (hyperplane.indexAt p) ≠ 0 := hyperplane.mem_domain p
  change p.rep i / _ ≠ 0 ↔ p.rep i ≠ 0
  simp [h]

end ComplexGeometry.ProjectivePlane
