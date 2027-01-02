module
import ComplexGeometry.Curve.Sphere.LocalMultiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import ComplexGeometry.Curve.Sphere.Branched.DihedralMap
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity

/-! # Local multiplicities at zero and infinity for dihedral maps -/

public noncomputable section
open Function Filter Set IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

/-- A dihedral map with positive exponent sends zero to one. -/
theorem dihedralSphereMap_zero (n : ℕ) (hn : 0 < n) :
    dihedralSphereMap n ↑(0 : ℂ) = ↑(1 : ℂ) := by
  rw [dihedralSphereMap_finite n 0 (by simp [hn.ne'])]
  simp [hn.ne']

/-- The local multiplicity at zero is the exponent. -/
theorem dihedralSphereMap_localMultiplicity_zero (n : ℕ) (hn : 0 < n) :
    localMultiplicity (dihedralSphereMap n) ↑(0 : ℂ) = n := by
  rw [localMultiplicity_sphere_finite_finite _ 0 1 (dihedralSphereMap_zero n hn)]
  let u : ℂ → ℂ := fun w ↦ 4 / (w^n-1)^2
  have hd : AnalyticAt ℂ (fun w : ℂ ↦ (w^n-1)^2) 0 :=
    ((analyticAt_id.pow n).sub analyticAt_const).pow 2
  have hd0 : ((0 : ℂ)^n-1)^2 ≠ 0 := by simp [hn.ne']
  have hu : AnalyticAt ℂ u 0 := analyticAt_const.div hd hd0
  have hu0 : u 0 ≠ 0 := by simp [u, hn.ne']
  apply analyticOrderNatAt_of_local_factor _ u 0 n hu hu0
  have he : ∀ᶠ (w : ℂ) in 𝓝 0, w^n-1 ≠ 0 := by
    have h : AnalyticAt ℂ (fun w : ℂ ↦ w^n-1) 0 := (analyticAt_id.pow n).sub analyticAt_const
    exact h.continuousAt.eventually_ne (by simp [hn.ne'])
  filter_upwards [he] with w hw
  rw [dihedralSphereMap_finite n w hw, affine_coe]
  simp only [sub_zero, u]
  field_simp
  ring
/-- The local multiplicity at infinity is the exponent. -/
theorem dihedralSphereMap_localMultiplicity_infinity (n : ℕ) (hn : 0 < n) :
    localMultiplicity (dihedralSphereMap n) infinity = n := by
  rw [localMultiplicity_sphere_infinity_finite _ 1 (dihedralSphereMap_infinity n)]
  have he : (fun w : ℂ ↦ affine (dihedralSphereMap n (reciprocal ↑w)) - 1) =ᶠ[𝓝 0]
      (fun w : ℂ ↦ affine (dihedralSphereMap n ↑w) - 1) := by
    filter_upwards [dihedralSphereMap_reciprocal_eventually n hn] with w hw
    rw [hw]
  rw [analyticOrderNatAt, analyticOrderAt_congr he]
  change analyticOrderNatAt (fun w : ℂ ↦ affine (dihedralSphereMap n ↑w) - 1) 0 = n
  rw [← localMultiplicity_sphere_finite_finite _ 0 1 (dihedralSphereMap_zero n hn)]
  exact dihedralSphereMap_localMultiplicity_zero n hn
end ComplexGeometry
